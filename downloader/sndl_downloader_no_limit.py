#!/usr/bin/env python3
"""
SNDL PDF downloader for a systematic review (RIS in -> PDFs + updated RIS out).

Setup (once, in a terminal):
    pip install playwright
    playwright install chromium

Usage:
    python sndl_downloader.py --dry-run          # list what would be processed
    python sndl_downloader.py --max 3            # first real test: 3 papers only
    python sndl_downloader.py                    # normal run
    python sndl_downloader.py --retry-n          # also retry papers marked "n"
    python sndl_downloader.py --retry-not-handled  # retry "not handled" ones (after code updates)

Input : papers.ris            (never modified)
Output: papers_updated.ris    (same records + note "d" / "n" for processed ones)
        pdfs/                 (downloaded PDFs)
        results_log.csv       (one line per attempt)
        not_handled.txt       (papers that behaved unexpectedly, noted "not handled")
On the next run, papers_updated.ris is used automatically, so progress is kept.
"""
import argparse
import csv
import html
import json
import os
import random
import re
import sys
import tempfile
import time
from datetime import datetime
from difflib import SequenceMatcher
from pathlib import Path
from urllib.parse import urljoin, urlparse, urlunparse, quote, urlencode
from urllib.request import Request, urlopen

try:
    from playwright.sync_api import sync_playwright, Error as PWError
except ImportError:  # allows --dry-run / testing without playwright
    sync_playwright = None
    PWError = Exception

# ============================== CONFIG ==============================
BASE_DIR = Path(__file__).resolve().parent
SNDL_SUFFIX = "www.sndl1.arn.dz"
SNDL_HOME = "https://www.sndl1.arn.dz"

DELAY_RANGE = (15, 35)        # seconds between papers (random)
SHORT_DELAY_RANGE = (3, 4)    # shorter wait after a paper that was "not handled" because its provider
                              # is in TO_SKIP, or because it was an unknown site with no download button
MAX_PER_RUN = 40              # papers processed per run (stay polite)
PAGE_TIMEOUT_MS = 45_000
PDF_WAIT_SECONDS = 25         # wait after each click for a PDF to appear
CHALLENGE_WAIT_SECONDS = 180  # time you get to solve a robot check by hand
USE_UNDERSCORES = False       # True -> "My_Paper_Title.pdf" instead of "My Paper Title.pdf"
MAX_NAME_LEN = 150
BROWSER_CHANNEL = "chrome"    # "msedge" (Edge, already on Windows 10), "chrome", or "" for Playwright's Chromium
# BROWSER_CHANNEL = "msedge"
CROSSREF_EMAIL = ""           # optional: your e-mail (Crossref "polite" pool, faster/more stable)

# Publishers whose pages must be opened through SNDL. Others (e.g. open-access MDPI) are opened directly.
PROXY_PUBLISHERS = {"ieee", "springer", "tandf", "sciencedirect", "scopus"}

# Array of publishers to skip entirely (marked as 'not handled' immediately, no delay applied)
TO_SKIP = ["ieee", "sciencedirect"]

# Buttons to try, per publisher, in order (CSS or "xpath=..." selectors).
SPECIFIC = {
    "ieee": ["xpl-view-pdf a"],
    "springer": [
        "div.c-pdf-container a",
        "a:has-text('Download book PDF')",
        "a:has-text('Download PDF')",
    ],
    "sciencedirect": [
        "#article div.content-details-actions a:has-text('View PDF')",
        "a:has-text('View PDF')",
    ],
    "tandf": ["a.show-pdf"],
    "scopus": [
        "xpath=//*[@id='main']/div/section/article/div[1]/div[5]/div/button[1]",
        "button:has-text('View PDF')",
    ],
    "mdpi": [
        "xpath=//*[@id='article-layout']//a[contains(@href,'/pdf')]",
        "a:has-text('Download PDF')",
        '//*[@id="abstract"]/div[2]/article/div/div[9]/div/a[1]',
        '//*[@id="drop-download-1586868"]/a[1]'
    ],
}
# Used on every page after the specific ones (":has-text" is case-insensitive).
GENERIC = [
    "a:has-text('View PDF')",
    "button:has-text('View PDF')",
    "a:has-text('Download PDF')",
    "button:has-text('Download PDF')",
    "a:has-text('Download book')",
    "a:has-text('Download full text')",
    "a[href$='.pdf']",
    "a[href*='/pdf/']",
    "a:has-text('PDF')",
]
CHALLENGE_MARKERS = [
    "verify you are human", "are you a robot", "checking your browser",
    "unusual traffic", "press & hold", "verifying you are human",
]
# ====================================================================


DEBUG_LOG = BASE_DIR / "debug.log"


def dbg(msg, show=False):
    """Timestamped line in debug.log (and on screen if show=True)."""
    try:
        with open(DEBUG_LOG, "a", encoding="utf-8") as f:
            f.write(f"{datetime.now().strftime('%H:%M:%S')} {msg}\n")
    except Exception:
        pass
    if show:
        print(msg)


class UsageLimit(Exception):
    pass


class NotHandled(Exception):
    """The paper behaved in a way this script has no handling for."""


class SkippedProvider(Exception):
    """The paper belongs to a provider in TO_SKIP."""


class SessionLost(Exception):
    """SNDL sent us back to its portal / login page."""


# ----------------------------- RIS handling -----------------------------
TAG_RE = re.compile(r"^([A-Z][A-Z0-9])  - ?(.*)$")
DOI_RE = re.compile(r"10\.\d{4,9}/[^\s\"'<>]+", re.I)
DOI_TAGS = ["DO", "UR", "M3", "N1", "ID", "AN", "LK", "L1", "L2", "L3", "L4", "M1", "M2",
            "C1", "C2", "C3", "C4", "C5", "C6", "C7", "C8", "DB", "DP"]


class Record:
    def __init__(self):
        self.entries = []  # [tag, value]

    def first(self, *tags):
        for t, v in self.entries:
            if t in tags and v.strip():
                return v.strip()
        return ""

    def all(self, tag):
        return [v for t, v in self.entries if t == tag]

    @property
    def type(self):
        return self.first("TY")

    @property
    def title(self):
        return self.first("TI", "T1")

    @property
    def doi(self):
        """DOI from the DO field, otherwise from any identifier-like field (UR, N1, M3, ...)."""
        for tag in DOI_TAGS:  # DO first, then the others in order
            for t, v in self.entries:
                if t == tag:
                    m = DOI_RE.search(html.unescape(v))
                    if m:
                        return m.group(0).rstrip(".,;)]}>")
        return ""

    @property
    def url(self):
        for u in self.all("UR"):
            if u.strip().lower().startswith("http"):
                return u.strip()
        return ""


def parse_ris(text):
    records, cur = [], None
    for line in text.splitlines():
        m = TAG_RE.match(line)
        if m:
            tag, val = m.group(1), m.group(2)
            if tag == "TY":
                cur = Record()
                records.append(cur)
            if cur is None:
                continue
            if tag == "ER":
                cur = None
                continue
            cur.entries.append([tag, val])
        elif cur is not None and cur.entries and line.strip():
            cur.entries[-1][1] += "\n" + line  # continuation line
    return records


def write_ris(records, path):
    out = []
    for r in records:
        for tag, val in r.entries:
            out.append(f"{tag}  - {val}")
        out.append("ER  - ")
        out.append("")
    tmp = Path(str(path) + ".tmp")
    tmp.write_text("\n".join(out), encoding="utf-8")
    os.replace(tmp, path)


def note_text(v):
    v = re.sub(r"<[^>]+>", " ", v)
    return re.sub(r"\s+", " ", html.unescape(v)).strip().lower()


def status_of(rec):
    notes = [note_text(v) for v in rec.all("N1")]
    if "d" in notes:
        return "d"
    if "not handled" in notes:
        return "nh"
    if "n" in notes:
        return "n"
    return ""


def has_pdf_attachment(rec):
    return any(v.split(";")[0].strip().lower().endswith(".pdf") for v in rec.all("L1"))


def set_note(rec, status):
    rec.entries = [e for e in rec.entries
                   if not (e[0] == "N1" and note_text(e[1]) in ("d", "n", "not handled"))]
    rec.entries.append(["N1", f'<div data-schema-version="9"><p>{status}</p></div>'])


# ----------------------------- helpers -----------------------------
def is_closed_error(e):
    return type(e).__name__ == "TargetClosedError" or "has been closed" in str(e)


def to_sndl(url):
    """ieeexplore.ieee.org -> ieeexplore-ieee-org.www.sndl1.arn.dz (EZproxy style)."""
    p = urlparse(url)
    host = p.hostname or ""
    if host.endswith(SNDL_SUFFIX):
        return url
    new = host.replace("-", "--").replace(".", "-") + "." + SNDL_SUFFIX
    return urlunparse(p._replace(netloc=new))


def clean_filename(title, is_book):
    name = re.sub(r":(?=\S)", " ", title)          # "A:B" -> "A B"
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "", name)
    name = re.sub(r"\s+", " ", name).strip().rstrip(". ")
    name = name[:MAX_NAME_LEN].rstrip(". ") or "untitled"
    if USE_UNDERSCORES:
        name = name.replace(" ", "_")
    return f"(book) {name}" if is_book else name


def unique_path(folder, base):
    p = folder / f"{base}.pdf"
    i = 2
    while p.exists():
        p = folder / f"{base} ({i}).pdf"
        i += 1
    return p


def is_pdf(data):
    return bool(data) and len(data) > 1000 and b"%PDF" in data[:1024]


def check_body_for_limit(data, url=""):
    if data and b"usage limit exceeded" in data[:3000].lower():
        raise UsageLimit(url)


KNOWN_HOSTS = {
    "ieeexplore.ieee.org": "ieee",
    "link.springer.com": "springer",
    "www.tandfonline.com": "tandf", "tandfonline.com": "tandf",
    "www.sciencedirect.com": "sciencedirect", "sciencedirect.com": "sciencedirect",
    "linkinghub.elsevier.com": "sciencedirect",
    "www.scopus.com": "scopus", "scopus.com": "scopus",
    "www.mdpi.com": "mdpi", "mdpi.com": "mdpi",
}


def real_host(url):
    """Host of a URL, with the SNDL suffix undone (ieeexplore-ieee-org.www.sndl1.arn.dz -> ieeexplore.ieee.org)."""
    h = (urlparse(url).hostname or "").lower()
    if h.endswith("." + SNDL_SUFFIX):
        h = h[: -len(SNDL_SUFFIX) - 1]
        h = h.replace("--", "\0").replace("-", ".").replace("\0", "-")
    return h


def publisher_of(url):
    """Which of the handled databases a page belongs to ("generic" = any other site)."""
    return KNOWN_HOSTS.get(real_host(url), "generic")


def guess_publisher(rec):
    """Guess publisher from DOI prefix FIRST, then all URLs in the record."""
    if rec.doi:
        doi = rec.doi.lower()
        if doi.startswith("10.1109/"): return "ieee"
        if doi.startswith(("10.1007/", "10.1038/")): return "springer"
        if doi.startswith("10.1016/"): return "sciencedirect"
        if doi.startswith("10.1080/"): return "tandf"
        if doi.startswith("10.3390/"): return "mdpi"
    for u in rec.all("UR"):
        pub = publisher_of(u.strip())
        if pub != "generic":
            return pub
    return "generic"


def _norm_title(t):
    t = re.sub(r"<[^>]+>", " ", html.unescape(t or "")).lower()
    return re.sub(r"[^a-z0-9]+", " ", t).strip()


def pick_best_doi(items, title, threshold=0.93):
    best, best_score = "", 0.0
    for it in items:
        for cand in it.get("title") or []:
            score = SequenceMatcher(None, _norm_title(title), _norm_title(cand)).ratio()
            if score > best_score:
                best, best_score = it.get("DOI", ""), score
    return best if best_score >= threshold else ""


def crossref_doi(title):
    """Find a DOI by title (only accepted when the title matches almost exactly)."""
    try:
        q = urlencode({"query.bibliographic": title, "rows": 3, "select": "DOI,title"})
        ua = "sndl-downloader/1.0" + (f" (mailto:{CROSSREF_EMAIL})" if CROSSREF_EMAIL else "")
        with urlopen(Request("https://api.crossref.org/works?" + q, headers={"User-Agent": ua}),
                     timeout=20) as r:
            items = json.load(r)["message"]["items"]
        return pick_best_doi(items, title)
    except Exception:
        return ""


# ----------------------------- browser session -----------------------------
class Session:
    def __init__(self, ctx):
        self.ctx = ctx
        self._main = ctx.pages[0] if ctx.pages else ctx.new_page()
        self._keeper = None  # a tab that is never used/closed, so the browser can't exit by accident
        self.quiet = False   # True while we close tabs ourselves
        self.pdf_responses = []
        self.downloads = []
        self.unexpected = ""
        self.direct_hosts = set()  # hosts SNDL could not serve (opened directly)
        ctx.on("close", lambda *_: dbg("BROWSER/CONTEXT CLOSED", show=True))
        ctx.on("response", self._on_response)
        ctx.on("page", self._hook_page)
        for p in ctx.pages:
            self._hook_page(p)

    @property
    def main(self):
        """The working tab. If it was closed (login pop-up, user closed it...), use another one."""
        if self._main is None or self._main.is_closed():
            live = [p for p in self.ctx.pages if not p.is_closed() and p is not self._keeper]
            self._main = live[-1] if live else self.ctx.new_page()
        return self._main

    def setup_tabs(self):
        """After login: keep your logged-in tab open as the 'keeper', and work in a fresh tab."""
        live = [p for p in self.ctx.pages if not p.is_closed()]
        self._keeper = live[-1] if live else self.ctx.new_page()
        self._main = self.ctx.new_page()

    def alive(self):
        self.quiet = True
        try:
            self.ctx.new_page().close()
            return True
        except Exception:
            return False
        finally:
            self.quiet = False

    def pause(self, ms):
        """Wait while still processing browser events (never time.sleep)."""
        try:
            self.main.wait_for_timeout(ms)
        except PWError as e:
            if not is_closed_error(e):
                raise
            self.main.wait_for_timeout(ms)  # tab was closed meanwhile; main now points to a live one

    # --- event capture ---
    def _hook_page(self, page):
        page.on("download", lambda d: self.downloads.append(d))
        dbg("tab opened")
        page.on("close", lambda p: dbg(f"tab closed: {p.url[:110]}", show=not self.quiet))
        page.on("crash", lambda p: dbg(f"TAB CRASHED: {p.url[:110]}", show=True))
        page.on("framenavigated",
                lambda f: dbg(f"navigated: {f.url[:130]}") if f == f.page.main_frame else None)

    def _on_response(self, r):
        try:
            ct = (r.headers.get("content-type") or "").lower()
            if r.status == 200 and ("application/pdf" in ct or (
                    "octet-stream" in ct and urlparse(r.url).path.lower().endswith(".pdf"))):
                dbg(f"PDF response: {r.url[:130]}")
                self.pdf_responses.append(r)
        except Exception:
            pass

    def reset_capture(self):
        self.pdf_responses.clear()
        self.downloads.clear()
        self.unexpected = ""

    def close_extra(self):
        self.quiet = True
        try:
            keep = (self.main, self._keeper)
            for p in list(self.ctx.pages):
                if p not in keep:
                    try:
                        p.close()
                    except Exception:
                        pass
        finally:
            self.quiet = False

    # --- page state checks ---
    def inspect_pages(self):
        """Raise UsageLimit if the limit page shows; return True if a robot check shows."""
        challenge = False
        for p in list(self.ctx.pages):
            try:
                if p.is_closed():
                    continue
                title = (p.title() or "").lower()
                text = p.inner_text("body", timeout=1000).lower()
            except Exception:
                continue
            if "usage limit exceeded" in text[:3000]:
                raise UsageLimit(p.url)
            if "just a moment" in title or (
                    len(text) < 2500 and any(m in text or m in title for m in CHALLENGE_MARKERS)):
                challenge = True
        return challenge

    def settle(self):
        if not self.inspect_pages():
            return
        print("  !! Robot check detected - please solve it in the browser "
              f"(waiting up to {CHALLENGE_WAIT_SECONDS}s)...")
        end = time.time() + CHALLENGE_WAIT_SECONDS
        while time.time() < end:
            self.pause(1500)
            if not self.inspect_pages():
                print("  robot check cleared.")
                return
        raise TimeoutError("robot check was not solved in time")

    # --- navigation ---
    def goto(self, url, page=None):
        page = page or self.main
        for attempt_no in (1, 2):
            try:
                page.goto(url, wait_until="domcontentloaded", timeout=PAGE_TIMEOUT_MS)
                break
            except PWError as e:
                if "Download is starting" in str(e):  # direct download is fine
                    break
                if is_closed_error(e) and attempt_no == 1:  # tab vanished: use a live one
                    page = self.main
                    continue
                raise
        self.pause(1500)
        self.settle()

    def resolve_doi(self, doi):
        """Follow doi.org redirects without loading the (unproxied) publisher page."""
        url = "https://doi.org/" + quote(doi, safe="/()<>;:")
        for _ in range(5):
            try:
                r = self.ctx.request.get(url, max_redirects=0, timeout=30000)
            except Exception:
                return None
            loc = r.headers.get("location")
            if 300 <= r.status < 400 and loc:
                url = urljoin(url, loc)
                if "doi.org" not in (urlparse(url).hostname or ""):
                    return url
            else:
                break
        return None

    def goto_via_sndl(self, url, page=None):
        """Open a known database through SNDL; if SNDL cannot serve it, open it directly."""
        try:
            self.goto(to_sndl(url), page)
        except PWError as e:
            if is_closed_error(e):
                raise
            print(f"  SNDL could not open this page ({str(e).splitlines()[0][:80]}); opening it directly")
            self.direct_hosts.add(urlparse(url).hostname)
            self.goto(url, page)

    def go_to(self, target):
        """Known databases go through SNDL; any other site is opened as-is."""
        if publisher_of(target) in PROXY_PUBLISHERS:
            self.goto_via_sndl(target)
        else:
            self.goto(target)

    def open_article(self, rec):
        self.direct_hosts.clear()
        if rec.doi:
            target = self.resolve_doi(rec.doi)
            if not target:  # could not resolve via redirects -> let the browser follow doi.org
                target = "https://doi.org/" + quote(rec.doi, safe="/()<>;:")
        else:
            target = rec.url

        # Check if resolved target is in TO_SKIP before opening the browser tab
        pub = publisher_of(target)
        if pub in TO_SKIP:
            raise SkippedProvider(pub)

        self.go_to(target)

        for _ in range(3):  # make sure publishers that need SNDL are opened through SNDL
            url = self.main.url
            pub = publisher_of(url)
            if pub in TO_SKIP:
                raise SkippedProvider(pub)
            host = urlparse(url).hostname or ""
            if host == SNDL_SUFFIX:
                raise SessionLost(url)
            if (pub in PROXY_PUBLISHERS and not host.endswith(SNDL_SUFFIX)
                    and host not in self.direct_hosts):
                self.goto_via_sndl(url)
                continue
            break
        if "linkinghub" in self.main.url:  # Elsevier hop -> ScienceDirect
            if "sciencedirect" in TO_SKIP:
                raise SkippedProvider("sciencedirect")
            try:
                self.main.wait_for_url(re.compile("sciencedirect"), timeout=20000)
            except Exception:
                pass
            self.settle()
        self.landing_url = self.main.url

    # --- PDF extraction ---
    def try_collect(self):
        while self.downloads:
            d = self.downloads.pop(0)
            try:
                tmp = Path(tempfile.mkdtemp()) / "dl.pdf"
                d.save_as(str(tmp))
                data = tmp.read_bytes()
                if is_pdf(data):
                    return data
                self.unexpected = f"download is not a PDF: {d.suggested_filename}"
            except Exception:
                pass
        while self.pdf_responses:
            r = self.pdf_responses.pop(0)
            data = None
            try:
                data = self.ctx.request.get(r.url, timeout=60000).body()
            except Exception:
                data = None
            if not is_pdf(data):
                try:
                    data = r.body()
                except Exception:
                    pass
            check_body_for_limit(data, r.url)
            if is_pdf(data):
                return data
        return None

    def wait_for_pdf(self, seconds):
        end = time.time() + seconds
        while time.time() < end:
            data = self.try_collect()
            if data:
                return data
            self.settle()
            self.pause(700)
        return self.try_collect()

    @staticmethod
    def find_clickable(page, selectors, skip):
        for sel in selectors:
            if (page.url, sel) in skip:
                continue
            try:
                loc = page.locator(sel)
                for i in range(min(loc.count(), 5)):
                    el = loc.nth(i)
                    if el.is_visible():
                        return el, sel
            except Exception:
                continue
        return None, None

    def fetch_pdf(self, rec):
        page = self.main
        pub = publisher_of(page.url)
        if pub in TO_SKIP:
            raise SkippedProvider(pub)
        selectors = SPECIFIC.get(pub, []) + GENERIC
        skip = set()
        for _ in range(4):  # landing page -> (redirect page) -> (download page) ...
            el, sel = self.find_clickable(page, selectors, skip)
            if el is None:
                break
            skip.add((page.url, sel))
            print(f"  clicking [{pub}] {sel[:60]}")
            self.reset_capture()
            try:
                el.click(timeout=10000)
            except Exception:
                try:
                    el.click(timeout=5000, force=True)
                except Exception:
                    continue
            data = self.wait_for_pdf(PDF_WAIT_SECONDS)
            if data:
                return data
            if self.unexpected:
                raise NotHandled(self.unexpected)
            page = self.ctx.pages[-1]
            if page.is_closed():
                page = self.main
            url = page.url
            if url.startswith(("about:", "chrome-error")):
                raise RuntimeError(f"blank/error page after click: {url}")
            pub = publisher_of(url)
            if pub in TO_SKIP:
                raise SkippedProvider(pub)
            host = urlparse(url).hostname or ""
            if (pub in PROXY_PUBLISHERS and not host.endswith(SNDL_SUFFIX)
                    and host not in self.direct_hosts):
                self.goto_via_sndl(url, page)  # e.g. Scopus -> IEEE / Springer / ScienceDirect
            selectors = SPECIFIC.get(pub, []) + GENERIC

        # direct-URL fallbacks (no button found / button failed)
        if rec.doi:
            p = urlparse(page.url)
            base = f"{p.scheme}://{p.netloc}"
            pub = publisher_of(page.url)
            cands = []
            if pub == "springer":
                cands.append(f"{base}/content/pdf/{rec.doi}.pdf")
            elif pub == "tandf":
                cands.append(f"{base}/doi/pdf/{rec.doi}?download=true")
            for u in cands:
                try:
                    body = self.ctx.request.get(u, timeout=60000).body()
                except Exception:
                    continue
                check_body_for_limit(body, u)
                if is_pdf(body):
                    return body
        if publisher_of(page.url) == "generic":
            raise NotHandled(f"unknown site, no download button found: {page.url[:150]}")
        return None


def prefer_pdf_downloads(profile_dir):
    """Make Chromium download PDFs instead of showing them in its viewer (more reliable to capture)."""
    try:
        d = Path(profile_dir) / "Default"
        d.mkdir(parents=True, exist_ok=True)
        f = d / "Preferences"
        prefs = json.loads(f.read_text(encoding="utf-8")) if f.exists() else {}
        prefs.setdefault("plugins", {})["always_open_pdf_externally"] = True
        prefs.setdefault("download", {})["prompt_for_download"] = False
        f.write_text(json.dumps(prefs), encoding="utf-8")
    except Exception:
        pass


# ----------------------------- main -----------------------------
def log_row(path, status, rec, detail):
    new = not path.exists()
    with open(path, "a", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        if new:
            w.writerow(["time", "status", "title", "doi", "detail"])
        w.writerow([datetime.now().isoformat(timespec="seconds"), status, rec.title, rec.doi, detail])


def log_not_handled(path, rec, reason):
    with open(path, "a", encoding="utf-8") as f:
        f.write(f"{datetime.now().isoformat(timespec='seconds')} | {rec.title} | "
                f"doi: {rec.doi or '-'} | {reason}\n")


def main():
    try:
        sys.stdout.reconfigure(errors="replace")
    except Exception:
        pass
    ap = argparse.ArgumentParser()
    ap.add_argument("--ris", default=str(BASE_DIR / "papers.ris"))
    ap.add_argument("--out-dir", default=str(BASE_DIR / "pdfs"))
    ap.add_argument("--max", type=int, default=MAX_PER_RUN)
    ap.add_argument("--retry-n", action="store_true", help='also retry papers noted "n"')
    ap.add_argument("--retry-not-handled", action="store_true",
                    help='also retry papers noted "not handled"')
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    ris_path = Path(args.ris)
    out_ris = ris_path.with_name(ris_path.stem + "_updated.ris")
    src = out_ris if out_ris.exists() else ris_path
    print(f"Reading {src}")
    records = parse_ris(src.read_text(encoding="utf-8-sig"))
    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    log_path = BASE_DIR / "results_log.csv"
    nh_path = BASE_DIR / "not_handled.txt"

    pending, skipped = [], {"d": 0, "n": 0, "nh": 0, "pdf": 0}
    for r in records:
        st = status_of(r)
        if st == "d":
            skipped["d"] += 1
        elif st == "n" and not args.retry_n:
            skipped["n"] += 1
        elif st == "nh" and not args.retry_not_handled:
            skipped["nh"] += 1
        elif has_pdf_attachment(r):
            skipped["pdf"] += 1
        else:
            pending.append(r)
    print(f"{len(records)} records | skipped: {skipped['d']} done, {skipped['n']} noted n, "
          f"{skipped['nh']} not handled, "
          f"{skipped['pdf']} with PDF attached | {len(pending)} pending")

    if args.dry_run:
        for r in pending:
            print(f"- {clean_filename(r.title, r.type == 'BOOK')}.pdf   [doi: {r.doi or '-'}]")
        return
    if sync_playwright is None:
        sys.exit("Playwright is not installed: pip install playwright && playwright install chromium")
    if not pending:
        print("Nothing to do.")
        return

    limit_hit = False
    done_count = n_count = nh_count = limit_count = 0
    failures = []
    next_delay_range = DELAY_RANGE  # wait range before the next paper (set by handle())

    with sync_playwright() as pw:
        ctx = None
        for channel in ([BROWSER_CHANNEL] if BROWSER_CHANNEL else []) + [""]:
            profile = str(BASE_DIR / f"browser_profile_{channel or 'chromium'}")
            prefer_pdf_downloads(profile)
            try:
                kw = {"channel": channel} if channel else {}
                ctx = pw.chromium.launch_persistent_context(
                    profile, headless=False, accept_downloads=True,
                    args=["--hide-crash-restore-bubble"], **kw)
                print(f"Browser: {channel or 'Playwright Chromium'}")
                dbg(f"launched {channel or 'chromium'}")
                break
            except Exception as e:
                print(f"Could not start {channel or 'Chromium'}: {str(e).splitlines()[0][:100]}")
        if ctx is None:
            sys.exit("No browser could be started.")
        s = Session(ctx)
        s.main.goto(SNDL_HOME)
        input("\nLog in to SNDL in the browser window, then press ENTER here to start... ")
        s.setup_tabs()

        def attempt(rec, relogin=True):
            """-> (status, detail, was_skipped); status None = transient failure, 'd'/'n'/'nh' = final."""
            try:
                s.reset_capture()
                s.open_article(rec)
                data = s.fetch_pdf(rec)
            except UsageLimit as e:
                return "limit", f"usage limit exceeded ({e})", True
            except SkippedProvider as e:
                return "nh", f"skipped provider in TO_SKIP ({e})", True
            except NotHandled as e:
                return "nh", str(e), False
            except SessionLost:
                if not relogin:
                    return None, "SNDL session lost", False
                s.close_extra()
                input("\nSNDL sent you back to its portal (session expired?). Log in again in the "
                      "browser, then press ENTER to retry this paper... ")
                return attempt(rec, relogin=False)
            except Exception as e:
                if is_closed_error(e) and not s.alive():
                    raise  # the whole browser is gone: stop the run (progress is saved)
                return None, f"{type(e).__name__}: {str(e)[:200]}", False
            finally:
                try:
                    s.close_extra()
                except Exception:
                    pass
            if data is None:
                return "n", "no PDF button / no access", False
            path = unique_path(out_dir, clean_filename(rec.title, rec.type == "BOOK"))
            path.write_bytes(data)
            return "d", path.name, False

        def handle(rec, idx, total):
            """Returns (status, was_skipped)."""
            nonlocal done_count, n_count, nh_count, limit_count, next_delay_range
            print(f"[{idx}/{total}] {rec.title[:90]}")

            # 1. Fast pre-check before any Crossref or browser navigation
            pub_guess = guess_publisher(rec)
            if pub_guess in TO_SKIP:
                print(f"  DOI: {rec.doi or 'none'}")
                status, detail, was_skipped = "nh", f"skipped provider in TO_SKIP ({pub_guess})", True
            else:
                if not rec.doi and rec.title:
                    found = crossref_doi(rec.title)
                    if found:
                        rec.entries.append(["DO", found])  # kept in papers_updated.ris
                        print(f"  DOI not in record, found via Crossref: {found}")
                        # Check again in case Crossref just found a skipped DOI prefix
                        pub_guess = guess_publisher(rec)
                print(f"  DOI: {rec.doi or 'none'}" + ("" if rec.doi or not rec.url else "  (falling back to URL)"))
                
                if pub_guess in TO_SKIP:
                    status, detail, was_skipped = "nh", f"skipped provider in TO_SKIP ({pub_guess})", True
                elif not rec.doi and not rec.url:
                    status, detail, was_skipped = "n", "no DOI or URL in record", True
                else:
                    status, detail, was_skipped = attempt(rec)

            # Short wait after "nh: skipped provider in TO_SKIP" or "unknown site, no download button"
            short_wait = status == "nh" and (
                detail.startswith("skipped provider in TO_SKIP") or detail.startswith("unknown site"))
            next_delay_range = SHORT_DELAY_RANGE if short_wait else DELAY_RANGE

            if status == "limit":
                # Usage limit: no note, RIS untouched (paper stays pending for the next run)
                limit_count += 1
                log_row(log_path, "limit", rec, detail)
                print(f"  -> usage limit exceeded: moving to next paper (no note added)")
                return status, True

            if status:
                set_note(rec, "not handled" if status == "nh" else status)
                write_ris(records, out_ris)
                done_count += status == "d"
                n_count += status == "n"
                if status == "nh":
                    nh_count += 1
                    log_not_handled(nh_path, rec, detail)
            log_row(log_path, status or "error", rec, detail)
            print(f"  -> {status or 'ERROR (will retry later)'}: {detail}")
            return status, was_skipped

        try:
            total = min(len(pending), args.max)
            need_delay = False
            
            for i, rec in enumerate(pending[:total], 1):
                # Pre-check if this record will immediately skip so we don't wait BEFORE it either
                will_skip_immediately = guess_publisher(rec) in TO_SKIP or (not rec.doi and not rec.url and not rec.title)
                
                if need_delay and not will_skip_immediately:
                    wait = random.uniform(*next_delay_range)
                    print(f"  (waiting {wait:.0f}s)")
                    s.pause(int(wait * 1000))
                
                status, was_skipped = handle(rec, i, total)
                if status is None:
                    failures.append(rec)
                
                # Usage limit -> go straight to the next paper, no delay
                if status == "limit":
                    need_delay = False
                # Only require a delay before the next non-skipped paper if this paper wasn't skipped
                elif not was_skipped:
                    need_delay = True

            if failures:
                print(f"\nRetrying {len(failures)} papers that errored...")
                for i, rec in enumerate(failures, 1):
                    wait = random.uniform(*DELAY_RANGE)
                    print(f"  (waiting {wait:.0f}s)")
                    s.pause(int(wait * 1000))
                    handle(rec, i, len(failures))
                    
        except UsageLimit as e:
            limit_hit = True
            print(f"\n*** USAGE LIMIT EXCEEDED ({e}). Stopping. Progress is saved. ***")
            pass
        except KeyboardInterrupt:
            print("\nInterrupted. Progress is saved.")
        except PWError as e:
            if not is_closed_error(e):
                raise
            print("\nThe browser window was closed. Progress is saved - just run the script again.")
        finally:
            write_ris(records, out_ris)
            try:
                ctx.close()
            except Exception:
                pass

    print(f"\nFinished: {done_count} downloaded (d), {n_count} not available (n), "
          f"{nh_count} not handled (see not_handled.txt), "
          f"{limit_count} hit the usage limit (left un-noted), "
          f"{len(pending) - done_count - n_count - nh_count} still pending."
          f"{' Usage limit hit.' if limit_hit else ''}")
    print(f"Updated RIS: {out_ris}\nLog: {log_path}")


if __name__ == "__main__":
    main()
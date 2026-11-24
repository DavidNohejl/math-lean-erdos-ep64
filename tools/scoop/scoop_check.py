#!/usr/bin/env python3
"""
scoop_check.py - "have we been scooped?" monitor for the EP64 / planar-cubic Erdos-Gyarfas work.

Stdlib only.  Run it on a machine with normal internet access (not a sandbox with an allowlist).

    python scoop_check.py                 # full run, prints report, writes scoop_report.md + scoop_state.json
    python scoop_check.py --only arxiv,openalex
    python scoop_check.py --all           # show everything, not only items new since the last run
    GITHUB_TOKEN=ghp_xxx python scoop_check.py   # enables GitHub code search + higher rate limits
    set MAILTO=you@example.com            # polite-pool identifier for OpenAlex / Crossref

Sources
  arxiv      arXiv API, several phrasings of the conjecture + your specific claims
  openalex   works citing Heckman-Krakovski (DOI 10.37236/3252), Markstrom, Ducoffe-Dumitru, Carr, Hegde et al.
  s2         Semantic Scholar citations of the same DOIs (optional; rate limited)
  github     repo / issue / (with token) code search + commit history of formal-conjectures 64.lean
  erdos      erdosproblems.com/64 page and forum thread (hash + diff of text), teorth/erdosproblems entry
  crossref   journal articles that cite HK 2013 (Crossref "cited-by" is partial, so this is a backstop)

Each hit is scored by keyword relevance to OUR claims (planar, cubic, 3-connected, discharging, edge-avoiding,
2-edge-cut, gadget ...).  Hits scoring >= --alert are flagged "!!!" and make the exit code 2.
Scheduling: Task Scheduler (Windows) / cron daily, e.g.  python scoop_check.py --alert 4 >> scoop.log
"""
import argparse, datetime as dt, hashlib, json, os, re, sys, time, difflib
import urllib.parse, urllib.request, urllib.error
import xml.etree.ElementTree as ET

_HERE = os.path.dirname(os.path.abspath(__file__))
STATE_FILE = os.path.join(_HERE, "scoop_state.json")
REPORT_FILE = os.path.join(_HERE, "scoop_report.md")
MAILTO = os.environ.get("MAILTO", "")
GH_TOKEN = os.environ.get("GITHUB_TOKEN", "")
UA = "scoop-check/1.0 (+EP64 research; %s)" % (MAILTO or "no-contact")

# ---------------------------------------------------------------- relevance scoring
KEYWORDS = {                     # term -> weight
    "cubic": 1, "3-connected": 2, "three-connected": 2, "planar": 2, "plane graph": 1,
    "discharging": 3, "heckman": 3, "krakovski": 3,
    "2-edge-cut": 3, "two-edge cut": 3, "2-cut": 2, "edge cut": 2, "gadget": 2, "two-attachment": 3,
    "avoiding an edge": 4, "avoids an edge": 4, "avoiding e": 2, "exempt edge": 4, "edge-avoid": 4,
    "every edge": 2, "minimal counterexample": 1, "power of two": 1, "power-of-two": 1, "2^m": 1,
    "lean": 1, "formaliz": 2, "formalis": 2, "mathlib": 2, "ep64": 4, "erdos 64": 3, "erdos problem 64": 3,
    "#64": 2, "proof of the erdos-gyarfas": 5, "resolves the erdos-gyarfas": 5, "counterexample to the erdos-gyarfas": 5,
}
def norm(s):
    s = (s or "").lower()
    for a, b in (("\u0151", "o"), ("\u00f6", "o"), ("\u00e1", "a"), ("\u2013", "-"), ("\u2011", "-"), ("\u2212", "-")):
        s = s.replace(a, b)
    return s
def score(text):
    t = norm(text); return sum(w for k, w in KEYWORDS.items() if k in t)

# ---------------------------------------------------------------- http helpers
def http(url, headers=None, timeout=40, retries=3, method="GET"):
    h = {"User-Agent": UA}; h.update(headers or {})
    for i in range(retries):
        try:
            req = urllib.request.Request(url, headers=h, method=method)
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.read().decode("utf-8", "replace")
        except urllib.error.HTTPError as e:
            if e.code in (403, 429, 503) and i < retries - 1:
                time.sleep(5 * (i + 1)); continue
            raise
        except (urllib.error.URLError, TimeoutError):
            if i == retries - 1: raise
            time.sleep(3)
def jget(url, headers=None):
    return json.loads(http(url, headers))
def gh_headers():
    h = {"Accept": "application/vnd.github+json"}
    if GH_TOKEN: h["Authorization"] = "Bearer " + GH_TOKEN
    return h

# ---------------------------------------------------------------- hit container
class Hit:
    def __init__(self, source, key, title, url, date="", extra=""):
        self.source, self.key, self.title, self.url, self.date, self.extra = source, key, title, url, date, extra
        self.score = score(title + " " + extra)
    def line(self):
        return "%s [%s] %s (%s) %s" % ("!!!" if self.score >= ALERT else "   ", self.score, self.title.strip()[:150], self.date, self.url)
ALERT = 4

# ---------------------------------------------------------------- sources
ARXIV_QUERIES = [
    'all:"Erdos-Gyarfas"', 'all:"Erd\u0151s-Gy\u00e1rf\u00e1s"', 'all:"Erdos Gyarfas conjecture"',
    'abs:"power of two" AND abs:cycle AND abs:"minimum degree"',
    'abs:"power of 2" AND abs:cycle AND abs:"minimum degree"',
    'abs:"power-of-two cycle"', 'abs:"cycle of length" AND abs:"power of two" AND abs:cubic',
    'abs:Erdos AND abs:Gyarfas AND abs:planar', 'abs:Erdos AND abs:Gyarfas AND abs:Lean',
    'abs:"Erdos problem 64"', 'abs:"Erdos Problem #64"',
    # our own claims, phrased the way someone else might phrase them:
    'abs:cubic AND abs:planar AND abs:"power of 2" AND abs:cycle AND abs:discharging',
    'abs:"avoiding an edge" AND abs:cycle AND abs:"power of"',
    'abs:"2-edge-cut" AND abs:"power of two" AND abs:cycle',
]
def src_arxiv(max_results=40):
    hits = []
    ns = {"a": "http://www.w3.org/2005/Atom"}
    for q in ARXIV_QUERIES:
        url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode(
            {"search_query": q, "start": 0, "max_results": max_results, "sortBy": "submittedDate", "sortOrder": "descending"})
        try: root = ET.fromstring(http(url))
        except Exception as e: print("  arxiv query failed (%s): %s" % (q, e), file=sys.stderr); continue
        for e in root.findall("a:entry", ns):
            aid = e.find("a:id", ns).text.strip()
            title = " ".join(e.find("a:title", ns).text.split())
            summ = " ".join(e.find("a:summary", ns).text.split())
            pub = e.find("a:published", ns).text[:10]
            authors = ", ".join(a.find("a:name", ns).text for a in e.findall("a:author", ns))
            hits.append(Hit("arxiv", aid.split("/abs/")[-1], title, aid, pub, summ + " " + authors))
        time.sleep(3.2)                       # arXiv API etiquette
    return dedupe(hits)

WATCHED_WORKS = {   # label -> DOI (OpenAlex resolves by doi:)
    "Heckman-Krakovski 2013": "10.37236/3252",
    "Daniel-Shauger / Markstrom lookups by title below": None,
}
WATCHED_TITLES = [
    "Extremal graphs for some problems on cycles in graphs",
    "Towards a more structured search for Erdos-Gyarfas counter-examples",
    "Every Minimal Counterexample to the Erdos-Gyarfas Conjecture is Predominantly Cubic",
    "Small graphs without power-of-two cycles",
    "Erdos-Gyarfas conjecture on graphs without long induced paths",
    "A 60-Vertex Lower Bound for Cubic Bipartite Counterexamples to the Erdos-Gyarfas Conjecture",
    "Three Graphs and the Erdos-Gyarfas Conjecture",
]
def oa(path, **params):
    if MAILTO: params["mailto"] = MAILTO
    return jget("https://api.openalex.org/%s?%s" % (path, urllib.parse.urlencode(params)))
def src_openalex():
    hits, ids = [], {}
    try:
        w = oa("works/doi:10.37236/3252"); ids["HK2013"] = w["id"].split("/")[-1]
    except Exception as e: print("  openalex HK lookup failed:", e, file=sys.stderr)
    for t in WATCHED_TITLES:
        try:
            r = oa("works", search=t, **{"per-page": 1})["results"]
            if r: ids[t[:40]] = r[0]["id"].split("/")[-1]
        except Exception as e: print("  openalex title lookup failed (%s): %s" % (t[:30], e), file=sys.stderr)
    for label, wid in ids.items():
        try:
            res = oa("works", filter="cites:" + wid, sort="publication_date:desc", **{"per-page": 50})["results"]
        except Exception as e: print("  openalex cites failed (%s): %s" % (label, e), file=sys.stderr); continue
        for r in res:
            doi = r.get("doi") or r["id"]
            hits.append(Hit("openalex", r["id"].split("/")[-1], r.get("title") or "(no title)", doi,
                            r.get("publication_date") or "", "cites " + label))
    # also plain keyword search (catches uncited preprints)
    for q in ("Erdos-Gyarfas conjecture", "power of two cycle minimum degree three", "Erdos problem 64"):
        try:
            for r in oa("works", search=q, sort="publication_date:desc", **{"per-page": 40})["results"]:
                doi = r.get("doi") or r["id"]
                hits.append(Hit("openalex", r["id"].split("/")[-1], r.get("title") or "(no title)", doi, r.get("publication_date") or "", "search " + q))
        except Exception as e: print("  openalex search failed:", e, file=sys.stderr)
    return dedupe(hits)

def src_s2():
    hits = []
    for doi in ("10.37236/3252",):
        try:
            d = jget("https://api.semanticscholar.org/graph/v1/paper/DOI:%s/citations?fields=title,year,externalIds,publicationDate,abstract&limit=100" % doi)
        except Exception as e: print("  s2 failed:", e, file=sys.stderr); continue
        for c in d.get("data", []):
            p = c["citingPaper"]; ex = p.get("externalIds") or {}
            url = ("https://arxiv.org/abs/" + ex["ArXiv"]) if ex.get("ArXiv") else ("https://doi.org/" + ex["DOI"] if ex.get("DOI") else "")
            hits.append(Hit("s2", p.get("paperId", ""), p.get("title") or "", url, p.get("publicationDate") or str(p.get("year") or ""), p.get("abstract") or ""))
    return dedupe(hits)

def src_crossref():
    hits = []
    try:
        d = jget("https://api.crossref.org/works?" + urllib.parse.urlencode(
            {"query.bibliographic": "Erdos-Gyarfas conjecture power of two cycles", "rows": 40, "sort": "published", "order": "desc",
             **({"mailto": MAILTO} if MAILTO else {})}))
        for it in d["message"]["items"]:
            t = " ".join(it.get("title") or ["(no title)"]); dp = it.get("issued", {}).get("date-parts", [[None]])[0]
            hits.append(Hit("crossref", it["DOI"], t, "https://doi.org/" + it["DOI"], "-".join(str(x) for x in dp if x)))
    except Exception as e: print("  crossref failed:", e, file=sys.stderr)
    return dedupe(hits)

GH_ISSUE_QUERIES = ['"Erdos 64"', '"Erdos #64"', '"Erdos problem 64"', 'Erdos-Gyarfas', '"power of two" cycle "minimum degree"', 'EP64 erdos']
GH_REPO_QUERIES = ["erdos gyarfas", "erdos-gyarfas", "erdos problem 64", "EP64 erdos lean", "power of two cycles cubic planar"]
GH_CODE_QUERIES = ["erdos_64 language:lean", "Erdos64 language:lean", "EP64 language:lean", "ErdosGyarfas language:lean",
                   "\"power of two\" cycle cubic planar discharging", "heckman krakovski discharging"]
def src_github():
    hits, H = [], gh_headers()
    def gj(path, **p): return jget("https://api.github.com/%s?%s" % (path, urllib.parse.urlencode(p)), H)
    for q in GH_REPO_QUERIES:
        try:
            for r in gj("search/repositories", q=q, sort="updated", order="desc", per_page=30)["items"]:
                hits.append(Hit("github-repo", r["full_name"], r["full_name"] + ": " + (r.get("description") or ""), r["html_url"], r["pushed_at"][:10], r.get("description") or ""))
        except Exception as e: print("  gh repo search failed (%s): %s" % (q, e), file=sys.stderr)
        time.sleep(2.2)
    for q in GH_ISSUE_QUERIES:
        try:
            for r in gj("search/issues", q=q, sort="updated", order="desc", per_page=30)["items"]:
                hits.append(Hit("github-issue", r["html_url"], r["title"], r["html_url"], r["updated_at"][:10], (r.get("body") or "")[:1500]))
        except Exception as e: print("  gh issue search failed (%s): %s" % (q, e), file=sys.stderr)
        time.sleep(2.2)
    if GH_TOKEN:
        for q in GH_CODE_QUERIES:
            try:
                for r in gj("search/code", q=q, per_page=30)["items"]:
                    hits.append(Hit("github-code", r["html_url"], r["repository"]["full_name"] + " / " + r["path"], r["html_url"], "", q))
            except Exception as e: print("  gh code search failed (%s): %s" % (q, e), file=sys.stderr)
            time.sleep(6)
    else:
        print("  (no GITHUB_TOKEN: skipping GitHub code search)", file=sys.stderr)
    # recent commits / PRs touching the formal-conjectures statement and Tao's database
    for repo, path in (("google-deepmind/formal-conjectures", "FormalConjectures/ErdosProblems/64.lean"),
                       ("teorth/erdosproblems", "data/problems.yaml")):
        try:
            for c in gj("repos/%s/commits" % repo, path=path, per_page=10):
                msg = c["commit"]["message"].split("\n")[0]
                hits.append(Hit("github-commit", c["sha"], "%s: %s" % (repo, msg), c["html_url"], c["commit"]["committer"]["date"][:10], path))
        except Exception as e: print("  gh commits failed (%s): %s" % (repo, e), file=sys.stderr)
    try:
        for r in gj("search/issues", q="repo:google-deepmind/formal-conjectures Erdos 64 OR Gyarfas", sort="updated", per_page=20)["items"]:
            hits.append(Hit("github-fc", r["html_url"], r["title"], r["html_url"], r["updated_at"][:10], (r.get("body") or "")[:800]))
    except Exception as e: print("  gh formal-conjectures issue search failed:", e, file=sys.stderr)
    return dedupe(hits)

def strip_html(h):
    h = re.sub(r"(?is)<(script|style).*?</\1>", " ", h)
    h = re.sub(r"(?s)<[^>]+>", "\n", h)
    h = re.sub(r"&nbsp;", " ", h); h = re.sub(r"&amp;", "&", h)
    return "\n".join(l.strip() for l in h.split("\n") if l.strip())
def src_erdos(state):
    """page-text snapshots; reports a unified diff of what changed since the last run."""
    hits, snaps = [], state.setdefault("snapshots", {})
    targets = {"erdosproblems.com/64": "https://www.erdosproblems.com/64",
               "erdosproblems.com forum thread 64": "https://www.erdosproblems.com/forum/thread/64",
               "teorth/erdosproblems yaml": "https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml",
               "formal-conjectures 64.lean": "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/64.lean"}
    for label, url in targets.items():
        try: raw = http(url)
        except Exception as e: print("  fetch failed (%s): %s" % (label, e), file=sys.stderr); continue
        if label.startswith("teorth"):          # keep only entry 64
            m = re.search(r"(?ms)^- number: [\"']?64[\"']?\s*$.*?(?=^- number:|\Z)", raw)
            text = m.group(0) if m else "(entry 64 not found)"
        elif url.endswith(".lean"): text = raw
        else: text = strip_html(raw)
        old = snaps.get(label, {}).get("text")
        h = hashlib.sha256(text.encode()).hexdigest()[:12]
        if old is None:
            hits.append(Hit("snapshot", label + "@" + h, label + ": first snapshot (%d chars)" % len(text), url, today(), "")); 
        elif old != text:
            diff = "\n".join(list(difflib.unified_diff(old.splitlines(), text.splitlines(), lineterm="", n=0))[:60])
            hits.append(Hit("snapshot", label + "@" + h, label + ": CHANGED since last run", url, today(), diff))
            print("\n--- diff for %s ---\n%s\n" % (label, diff))
        snaps[label] = {"text": text, "hash": h, "fetched": today()}
        # surface solved/status markers regardless of diff
        for pat in (r"(?i)\b(proved|disproved|solved|resolved|falsifiable|open)\b[^\n]{0,80}", r"(?i)heckman[^\n]{0,120}", r"(?i)planar[^\n]{0,120}", r"(?i)lean[^\n]{0,120}"):
            for m in list(re.finditer(pat, text))[:3]:
                print("  [%s] %s" % (label, m.group(0).strip()[:160]))
    return hits

# ---------------------------------------------------------------- plumbing
def today(): return dt.date.today().isoformat()
def dedupe(hits):
    seen, out = set(), []
    for h in hits:
        k = (h.source, h.key)
        if k not in seen: seen.add(k); out.append(h)
    return out
SOURCES = {"arxiv": src_arxiv, "openalex": src_openalex, "s2": src_s2, "crossref": src_crossref, "github": src_github}

def main():
    global ALERT
    _tools = os.path.abspath(os.path.join(_HERE, ".."))
    if _tools not in sys.path:
        sys.path.insert(0, _tools)
    from discord_progress import DiscordProgress

    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--only", help="comma list of: arxiv,openalex,s2,crossref,github,erdos")
    ap.add_argument("--all", action="store_true", help="print all hits, not just new ones")
    ap.add_argument("--alert", type=int, default=4, help="score at/above which a hit is flagged !!! (default 4)")
    ap.add_argument("--min", type=int, default=1, help="hide hits scoring below this (default 1)")
    ap.add_argument("--state", default=STATE_FILE)
    a = ap.parse_args(); ALERT = a.alert
    want = set((a.only or "arxiv,openalex,s2,crossref,github,erdos").split(","))
    state = json.load(open(a.state, encoding="utf-8")) if os.path.exists(a.state) else {}
    seen = set(state.get("seen", []))
    allhits = []
    ordered_srcs = [s for s in ("arxiv", "openalex", "s2", "crossref", "github", "erdos") if s in want]
    with DiscordProgress("scoop_check", total=len(ordered_srcs), detail="Checking literature sources...", unit="sources", ping_on_done=False) as dp:
        for i, name in enumerate(ordered_srcs, 1):
            if name == "erdos":
                print("== erdos / snapshots ...", flush=True); allhits += src_erdos(state)
            else:
                print("== %s ..." % name, flush=True)
                try: allhits += SOURCES[name]()
                except Exception as e: print("  %s failed: %s" % (name, e), file=sys.stderr)
            dp.update(i, detail=f"Checked {name} ({len(allhits)} hits so far)")
        new = [h for h in allhits if "%s|%s" % (h.source, h.key) not in seen]
        show = [h for h in (allhits if a.all else new) if h.score >= a.min or h.source == "snapshot"]
        show.sort(key=lambda h: (-h.score, h.date), reverse=False)
        out = ["# Scoop check %s" % dt.datetime.now().strftime("%Y-%m-%d %H:%M"),
               "%d hits total, %d new since last run, %d shown (min score %d, alert >= %d)\n" % (len(allhits), len(new), len(show), a.min, ALERT)]
        out += ["- " + h.line() for h in show]
        rep = "\n".join(out); print("\n" + rep)
        open(REPORT_FILE, "w", encoding="utf-8").write(rep + "\n")
        state["seen"] = sorted(seen | {"%s|%s" % (h.source, h.key) for h in allhits}); state["last_run"] = today()
        json.dump(state, open(a.state, "w", encoding="utf-8"), indent=1)
        alerts = [h for h in new if h.score >= ALERT]
        if alerts:
            top = "\n".join(f"- [{h.score}] {h.title} {h.url}" for h in alerts[:5])
            dp.finish(f"{len(alerts)} NEW high-relevance hit(s)!\n{top}", ok=True, ping=True)
            print("\n%d NEW high-relevance hit(s) - read these first." % len(alerts)); sys.exit(2)
        dp.finish(f"{len(allhits)} hits total, {len(new)} new, 0 alerts", ok=True, ping=False)

if __name__ == "__main__":
    main()
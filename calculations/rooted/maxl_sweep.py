#!/usr/bin/env python3
"""
maxl_sweep.py - Issue E1 triage: compare rooted-enumeration leaves & ub_leaf_dp scores
across increasing MAXL values (e.g. 2 -> 3 -> 4) for specified specs or the cheapest
nL=2 roots from calculations/cache/.

Streams live progress & ETA to Discord when DISCORD_WEBHOOK is configured.

Usage:
    python calculations/rooted/maxl_sweep.py --top 5 --maxls 2,3,4
    python calculations/rooted/maxl_sweep.py --specs calculations/ilp/open_two/53935e_4_5.spec --maxls 2,3,4,5
"""
import argparse
import collections
import concurrent.futures as cf
import glob
import os
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.abspath(os.path.join(HERE, "..", "..", "tools"))
sys.path.insert(0, HERE)
sys.path.insert(0, TOOLS)

from discord_progress import DiscordProgress
from score_leaf import parse
import ub_leaf_dp as D

SIZES = "3,5,6,7,9,10,11,12,13"


def find_bin():
    for b in (
        os.path.join(HERE, "grow_root_fast.exe"), os.path.join(HERE, "grow_root_fast"),
        os.path.join(HERE, "grow_root.exe"), os.path.join(HERE, "grow_root"),
    ):
        if os.path.exists(b):
            return os.path.abspath(b)
    sys.exit("grow_root_fast/grow_root binary not found in calculations/rooted/")


def _split_pfx(binp, spec, pfx, depth, maxl, maxdump, tmp_dir):
    safe = pfx.replace(".", "_") or "root"
    sf = os.path.join(tmp_dir, f"sp_{safe}_{depth}_L{maxl}.txt")
    lf = os.path.join(tmp_dir, f"sp_{safe}_{depth}_L{maxl}.leaves")
    env = dict(os.environ, GR_SPLIT=str(depth), GR_SPLITFILE=sf)
    if pfx:
        env["GR_PREFIX"] = pfx
    r = subprocess.run(
        [binp, spec, "10000000", SIZES, str(maxl), lf, str(maxdump)],
        capture_output=True, text=True, env=env, timeout=120, check=True,
    )
    kids = [l.strip() for l in open(sf).read().splitlines() if l.strip()] if os.path.exists(sf) else []
    m = re.search(r"nodes=(\d+).*complete_leaves=(\d+)", r.stdout)
    nodes = int(m.group(1)) if m else 0
    nleaves = int(m.group(2)) if m else 0
    txt = open(lf).read() if os.path.exists(lf) else ""
    for f in (sf, lf):
        try:
            os.remove(f)
        except OSError:
            pass
    return kids, nodes, nleaves, txt


def _run_chunk(args):
    binp, spec, pfx, cap, maxl, maxdump, tmo, tmp_dir = args
    safe = pfx.replace(".", "_") or "root"
    lf = os.path.join(tmp_dir, f"ch_{safe}_L{maxl}.leaves")
    env = dict(os.environ)
    if pfx:
        env["GR_PREFIX"] = pfx
    try:
        r = subprocess.run(
            [binp, spec, str(cap), SIZES, str(maxl), lf, str(maxdump)],
            capture_output=True, text=True, env=env, timeout=tmo,
        )
    except subprocess.TimeoutExpired:
        try:
            os.remove(lf)
        except OSError:
            pass
        return pfx, "TIMEOUT", 0, 0, ""
    out = r.stdout.strip()
    if r.returncode != 0 or "CAP HIT" in out:
        try:
            os.remove(lf)
        except OSError:
            pass
        return pfx, "CAP", 0, 0, ""
    m = re.search(r"nodes=(\d+) complete_leaves=(\d+)", out)
    nodes = int(m.group(1)) if m else 0
    nleaves = int(m.group(2)) if m else 0
    txt = open(lf).read() if os.path.exists(lf) else ""
    try:
        os.remove(lf)
    except OSError:
        pass
    return pfx, "OK", nodes, nleaves, txt


def _score_one_leaf(lf):
    D.STD_DEPTH = None
    D.UNAFF_D3 = False
    s_strict = D.analyse(lf, epsL=Fr(2, 3))[0]
    D.STD_DEPTH = 3
    D.UNAFF_D3 = False
    s_std3 = D.analyse(lf, epsL=Fr(2, 3))[0]
    D.STD_DEPTH = 3
    D.UNAFF_D3 = True
    s_d3u = D.analyse(lf, epsL=Fr(2, 3))[0]
    D.STD_DEPTH = None
    D.UNAFF_D3 = False
    return s_strict, s_std3, s_d3u


def run_spec(binp, spec, maxl, jobs=12, split0=2, resplit_step=2, chunk_cap=2_000_000, tmo=20, max_wall=120, maxdump=50_000):
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="ep64_maxl_") as tmp_dir:
        kids, tot_nodes, tot_leaves, root_txt = _split_pfx(binp, spec, "", split0, maxl, maxdump, tmp_dir)
        leaf_txts = [root_txt] if root_txt else []
        queue = collections.deque(kids)
        aborted = False
        with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
            inflight = {}
            while queue or inflight:
                if time.time() - t0 > max_wall:
                    aborted = True
                    for f in inflight:
                        f.cancel()
                    break
                while queue and len(inflight) < jobs * 2:
                    pfx = queue.popleft()
                    fut = ex.submit(_run_chunk, (binp, spec, pfx, chunk_cap, maxl, maxdump, tmo, tmp_dir))
                    inflight[fut] = pfx
                done_set, _ = cf.wait(list(inflight.keys()), timeout=1.0, return_when=cf.FIRST_COMPLETED)
                for fut in done_set:
                    pfx = inflight.pop(fut)
                    _, st, nd, lv, txt = fut.result()
                    if st == "OK":
                        tot_nodes += nd
                        tot_leaves += lv
                        if txt:
                            leaf_txts.append(txt)
                    else:
                        d_cur = len(pfx.split(".")) if pfx else 0
                        sub, snd, slv, stxt = _split_pfx(binp, spec, pfx, d_cur + resplit_step, maxl, maxdump, tmp_dir)
                        tot_nodes += snd
                        tot_leaves += slv
                        if stxt:
                            leaf_txts.append(stxt)
                        for c in reversed(sub):
                            queue.appendleft(c)
        if aborted:
            return dict(status="WALL_TIMEOUT", wall=time.time() - t0, nodes=tot_nodes, leaves=tot_leaves)
        lf_all = os.path.join(tmp_dir, "all.leaves")
        with open(lf_all, "w") as fo:
            for t in leaf_txts:
                fo.write(t)
        leaves = parse(lf_all)
        by_nl = collections.Counter(lf.get("nL", 0) for lf in leaves)
        if len(leaves) >= 16 and jobs > 1:
            with cf.ProcessPoolExecutor(max_workers=jobs) as pex:
                scored = list(pex.map(_score_one_leaf, leaves, chunksize=max(1, len(leaves) // (jobs * 4))))
        else:
            scored = [_score_one_leaf(lf) for lf in leaves]
        sc_strict = [x[0] for x in scored]
        sc_std3 = [x[1] for x in scored]
        sc_d3u = [x[2] for x in scored]
        return dict(
            status="OK",
            wall=time.time() - t0,
            nodes=tot_nodes,
            leaves=len(leaves),
            by_nl=dict(sorted(by_nl.items())),
            strict=float(max(sc_strict)) if sc_strict else 0.0,
            strict_ge8=sum(x >= 8 for x in sc_strict),
            std3=float(max(sc_std3)) if sc_std3 else 0.0,
            std3_ge8=sum(x >= 8 for x in sc_std3),
            d3u=float(max(sc_d3u)) if sc_d3u else 0.0,
            d3u_ge8=sum(x >= 8 for x in sc_d3u),
        )


def pick_top_nL2(cache_dir, top_n):
    rows = []
    for lf in sorted(glob.glob(os.path.join(cache_dir, "*_L2.leaves"))):
        if os.path.getsize(lf) == 0:
            continue
        has_nl2 = any("nL=2" in line for line in open(lf) if line.startswith("LEAF "))
        if not has_nl2:
            continue
        done_p = lf.replace(".leaves", ".done")
        spec_p = lf.replace(".leaves", ".spec")
        if not os.path.exists(spec_p):
            continue
        m = re.search(r"nodes=(\d+)", open(done_p).read()) if os.path.exists(done_p) else None
        nodes = int(m.group(1)) if m else 10**12
        rows.append((nodes, spec_p))
    rows.sort()
    return [sp for _, sp in rows[:top_n]]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--specs", nargs="*", default=[])
    ap.add_argument("--top", type=int, default=5, help="if --specs omitted, pick top N cheapest nL=2 roots from cache")
    ap.add_argument("--cache", default=os.path.abspath(os.path.join(HERE, "..", "cache")))
    ap.add_argument("--maxls", default="2,3,4")
    ap.add_argument("--jobs", type=int, default=min(12, os.cpu_count() or 4))
    ap.add_argument("--max-wall", type=int, default=90, help="per-(spec, MAXL) wall timeout in seconds")
    a = ap.parse_args()

    specs = [os.path.abspath(s) for s in a.specs] if a.specs else pick_top_nL2(a.cache, a.top)
    maxls = [int(x) for x in a.maxls.split(",")]
    binp = find_bin()

    print(f"Binary: {binp} | specs={len(specs)} | maxls={maxls} | jobs={a.jobs} | max_wall={a.max_wall}s")
    print(f"{'spec':<24} {'L':>2} {'status':<10} {'time':>6} {'nodes':>10} {'leaves':>6} {'strict':>7} {'std3':>7} {'d3_5.6':>7}  by_nL")
    print("-" * 108)

    total_runs = len(specs) * len(maxls)
    done_runs = 0
    raised_any = []
    with DiscordProgress(f"E1 MAXL sweep ({len(specs)} specs, L={a.maxls})", total=total_runs, unit="runs") as dp:
        for sp in specs:
            name = os.path.basename(sp).replace(".spec", "")
            base_d3u = None
            for ml in maxls:
                res = run_spec(binp, sp, ml, jobs=a.jobs, max_wall=a.max_wall)
                done_runs += 1
                if res["status"] != "OK":
                    print(f"{name:<24} {ml:>2} {res['status']:<10} {res['wall']:>5.1f}s {res['nodes']:>10,} {res['leaves']:>6}", flush=True)
                    dp.update(done_runs, detail=f"{name} L={ml}: {res['status']} ({res['nodes']:,} nodes)")
                    break
                if base_d3u is None:
                    base_d3u = res["d3u"]
                delta_tag = ""
                if res["d3u"] >= 8.0:
                    delta_tag = "  <-- OPEN (>=8)!"
                    raised_any.append((name, ml, base_d3u, res["d3u"]))
                elif res["d3u"] > base_d3u + 1e-6:
                    delta_tag = "  (d3_5.6 rose)"
                print(
                    f"{name:<24} {ml:>2} {'OK':<10} {res['wall']:>5.1f}s {res['nodes']:>10,} {res['leaves']:>6} "
                    f"{res['strict']:>7.2f} {res['std3']:>7.2f} {res['d3u']:>7.2f}  {res['by_nl']}{delta_tag}",
                    flush=True,
                )
                dp.update(
                    done_runs,
                    detail=f"{name} L={ml}: leaves={res['leaves']} std3={res['std3']:.2f} d3_5.6={res['d3u']:.2f}",
                )
        summary = f"Finished {done_runs}/{total_runs} runs | d3_5.6 >= 8 on {len(raised_any)} case(s)"
        if raised_any:
            summary += ": " + ", ".join(f"{n}@L{l}={ns:.2f}" for n, l, _, ns in raised_any[:5])
        dp.finish(summary, ok=(len(raised_any) == 0))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""r3_close.py - reproducible closure test for one (cluster, segment, |f'|, fedge) row.

Pipeline for a row and a bound MAXL on frozen (>=14) faces:
  1. mkspec.build_spec  -> spec of cluster + f', dual depth from f, R = 3.
  2. grow_root          -> all leaves (rooted enumeration, dyadic-cycle and <=2-cut pruning, FREEZE <= MAXL runs).
     Optional split: GR_SPLIT=d prints the node prefixes at depth d, one grow_root per prefix (GR_PREFIX).
  3. each leaf: Z(leaf) = ub_leaf_tight zone bound (without eps)
                        + max over e0 in edges(leaf) of  sum over frozen runs of eps_run(chain, e0).
     Leaf is CLOSED iff Z(leaf) < 8.
  4. row verdict: CLOSED(MAXL) iff no timeout, no node-cap hit, and every leaf is CLOSED.

Usage:  python3 r3_close.py ROW MAXL [--split d] [--jobs n] [--cap N] [--timeout s]
        ROW = index 0..9 of ROWS (python3 r3_close.py list)
"""
import sys, os, re, subprocess, time, argparse, itertools
from fractions import Fraction as Fr
from collections import Counter
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); os.chdir(HERE)
import geomlite as G, audit_v2 as A

def _clusters():
    out = _o()
    out.append(("(6^_3_6,6,3)", A.Patch("(6^_3_6,6,3)", G.build({"pre": [], "rest": [(6, False), (3, False)], "cap": 6})), (3, 5, 6, 9)))
    return out
_o = A.clusters; A.clusters = _clusters
import mkspec
from score_leaf import parse
import ub_leaf_tight as T
import eps2

SIZES = "3,5,6,7,9,10,11,12,13"
# (cluster, segment, |f'|, fedge); fedge=None: f' not adjacent to f.  Mirror rows (seg3 ~ seg1) omitted.
ROWS = [("(6^_3_6)", 1, 5, 1), ("(6^_3_6)", 2, 5, 1), ("(6^_3_6)", 2, 5, 2),
        ("(6^_3_6)", 2, 6, 1), ("(6^_3_6)", 2, 6, 2), ("(6^_3_6)", 2, 6, 3),
        ("(6^_3_6,6,3)", 0, 6, None), ("(6^_3_6,6,3)", 2, 6, 1), ("(6^_3_6,6,3)", 2, 6, 2), ("(6^_3_6,6,3)", 2, 6, 3)]

def tag(row, maxl):
    return re.sub(r"[^0-9a-z]+", "_", f"{row[0]}_{row[1]}_{row[2]}_{row[3]}_L{maxl}")

def grow(args):
    sp, cap, maxl, timeout, dump, env = args
    e = dict(os.environ); e.update(env)
    try:
        r = subprocess.run(["./grow_root", sp, str(cap), SIZES, str(maxl), dump, "100000000"], capture_output=True, text=True, timeout=timeout, env=e)
    except subprocess.TimeoutExpired:
        return None
    m = re.search(r"nodes=(\d+)( \(CAP HIT\))? complete_leaves=(\d+)", r.stdout)
    return (int(m.group(1)), bool(m.group(2)), int(m.group(3))) if m else None

# ---------- eps part: max over e0 of sum over frozen runs of eps_run(chain, e0) ----------
def frozen_runs(lf):
    deg = Counter()
    for a, b in lf['edges']: deg[a] += 1; deg[b] += 1
    B = lf['B']; m = len(B); op = [i for i in range(m) if deg[B[i][0]] == 2]; out = []
    for k in range(len(op)):
        i = op[k]; j = op[(k + 1) % len(op)]; l = (j - i) % m or m
        seg = [B[(i + t) % m] for t in range(l + 1)]
        if seg[0][1] >= 10: out.append(seg)
    return out

def chain(lf, seg):
    own = {}
    for fi, (s, d, cyc) in enumerate(lf['faces']):
        for i in range(len(cyc)): own[frozenset((cyc[i - 1], cyc[i]))] = (fi, s)
    seq = []
    for t in range(len(seg) - 1):
        o = own.get(frozenset((seg[t][0], seg[t + 1][0])))
        if o is not None and (not seq or seq[-1] != o): seq.append(o)
    return seq

def eps_sum(lf):
    runs = [chain(lf, s) for s in frozen_runs(lf)]
    edges = {}
    for fi, (s, d, cyc) in enumerate(lf['faces']):
        for i in range(len(cyc)): edges.setdefault(frozenset((cyc[i - 1], cyc[i])), set()).add(fi)
    best = Fr(0)
    for e, fs in edges.items():
        best = max(best, sum((eps2.eps_run([(s, fi in fs) for fi, s in seq]) for seq in runs), Fr(0)))
    return best

def score(lf):
    z, _ = T.analyse(lf, Fr(0), Fr(0))
    return z, eps_sum(lf)


# ---------- refinement for leaves with Z+eps >= 8: explicit frozen-face sizes ----------
DY = (4, 8, 16, 32, 64)
def has_cycle(edges, nv, e0, closes):
    """Dyadic cycle avoiding e0 in the leaf graph plus, for each (a,b,t) in closes, a path of t edges a..b."""
    adj = {}
    def add(a, b): adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    n = nv
    for a, b in edges:
        if e0 is not None and frozenset((a, b)) == e0: continue
        add(a, b)
    for a, b, t in closes:
        if t == 1:
            if b in adj.get(a, ()): return "chord"
            add(a, b)
        else:
            prev = a
            for _ in range(t - 1): add(prev, n); prev = n; n += 1
            add(prev, b)
    for L in DY:
        if L > n: break
        for s in sorted(adj):
            def dfs(v, plen, vis):
                if plen == L: return s in adj[v]
                for w in adj[v]:
                    if w in vis or w < s: continue
                    vis.add(w)
                    if dfs(w, plen + 1, vis): return True
                    vis.discard(w)
                return False
            if dfs(s, 1, {s}): return L
    return None

def refine(lf, Z, KS=(14, 17, 19)):
    """Leaf survives only if some e0 and some sizes (k_i in KS or 'big' = no cycle use) give Z + sum eps_i(k_i) >= 8
    and the graph closed at the finite k_i has no dyadic cycle avoiding e0. Returns the list of surviving (e0, tuple)."""
    runs = frozen_runs(lf); chains = [chain(lf, s) for s in runs]
    edges = [tuple(e) for e in lf["edges"]]; nv = max(max(e) for e in edges) + 1
    allE = {}
    for fi, (s, d, cyc) in enumerate(lf['faces']):
        for i in range(len(cyc)): allE.setdefault(frozenset((cyc[i - 1], cyc[i])), set()).add(fi)
    surv = []
    for e, fs in allE.items():
        per = [{k: eps2.eps_run([(s, fi in fs) for fi, s in ch], ks=[k]) for k in KS} for ch in chains]
        for tup in itertools.product(list(KS) + [None], repeat=len(runs)):
            if Z + sum((per[i][k] for i, k in enumerate(tup) if k), Fr(0)) < 8: continue
            closes = [(runs[i][0][0], runs[i][-1][0], tup[i] - (len(runs[i]) - 1)) for i in range(len(runs)) if tup[i]]
            if any(c[2] < 1 for c in closes): continue
            if has_cycle(edges, nv, e, closes) is None: surv.append((tuple(sorted(e)), tup))
    return surv

def _grow_idx(item):
    idx, args = item
    return idx, grow(args)

def _score_idx(item):
    idx, lf = item
    return idx, score(lf)

def main():
    _tools = os.path.abspath(os.path.join(HERE, "..", "..", "tools"))
    if _tools not in sys.path:
        sys.path.insert(0, _tools)
    from discord_progress import DiscordProgress

    ap = argparse.ArgumentParser(); ap.add_argument("row"); ap.add_argument("maxl", nargs="?", type=int, default=4)
    ap.add_argument("--split", type=int, default=0); ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    ap.add_argument("--cap", type=int, default=30000000); ap.add_argument("--timeout", type=int, default=240)
    a = ap.parse_args()
    if a.row == "list":
        for i, r in enumerate(ROWS): print(i, r)
        return
    row = ROWS[int(a.row)]; tg = tag(row, a.maxl); os.makedirs("out", exist_ok=True)
    sp = f"out/{tg}.spec"; mkspec.build_spec(row[0], row[1], row[2], 3, sp, fedge=row[3])
    t0 = time.time(); jobs = []; dumps = []
    with DiscordProgress(f"r3_close row={a.row} {row[0]} (L<={a.maxl})", detail="Preparing prefixes...", unit="jobs") as dp:
        if a.split:
            pf = f"out/{tg}.prefixes"; d0 = f"out/{tg}.root.dump"
            r = grow((sp, a.cap, a.maxl, a.timeout, d0, {"GR_SPLIT": str(a.split), "GR_SPLITFILE": pf}))
            if r is None:
                print("TIMEOUT in split pass")
                dp.finish("TIMEOUT in split pass", ok=False)
                return
            dumps.append(d0); pre = [l.strip() for l in open(pf) if l.strip()]
            for k, p in enumerate(pre): jobs.append((sp, a.cap, a.maxl, a.timeout, f"out/{tg}.p{k}.dump", {"GR_PREFIX": p}))
            print(f"split depth {a.split}: {len(pre)} prefixes")
        else:
            jobs.append((sp, a.cap, a.maxl, a.timeout, f"out/{tg}.dump", {}))
        for j in jobs:
            if os.path.exists(j[4]): os.remove(j[4])
        dp.update(0, total=len(jobs), detail=f"Enumerating {len(jobs)} jobs...", force=True)
        res = [None] * len(jobs)
        done_j = 0
        with Pool(a.jobs) as P:
            for idx, r in P.imap_unordered(_grow_idx, enumerate(jobs)):
                res[idx] = r
                done_j += 1
                dp.update(done_j, total=len(jobs), detail=f"Enum: {done_j}/{len(jobs)} jobs")
        bad = [i for i, r in enumerate(res) if r is None or r[1]]
        for j in jobs: dumps.append(j[4])
        leaves = []
        for d in dumps:
            if os.path.exists(d): leaves += parse(d)
        print(f"row {row} MAXL={a.maxl}: jobs={len(jobs)} timeouts/cap={len(bad)} leaves={len(leaves)} ({time.time()-t0:.0f}s)")
        if bad: print("UNDECIDED: jobs", bad[:20], "(timeout or node cap)")
        sc = [None] * len(leaves)
        if leaves:
            dp.update(0, total=len(leaves), detail=f"Scoring {len(leaves)} leaves...", force=True)
            done_l = 0
            with Pool(a.jobs) as P:
                for idx, s in P.imap_unordered(_score_idx, enumerate(leaves)):
                    sc[idx] = s
                    done_l += 1
                    dp.update(done_l, total=len(leaves), detail=f"Scoring: {done_l}/{len(leaves)} leaves")
        worst = max(((z + e) for z, e in sc), default=Fr(0))
        fails = [i for i, (z, e) in enumerate(sc) if z + e >= 8]
        print(f"leaf scores Z+eps: max={float(worst):.3f}  failing(>=8)={len(fails)}")
        if fails:
            real = []
            for i in fails:
                sv = refine(leaves[i], sc[i][0])
                print(f"  leaf {i}: Z={sc[i][0]} eps={sc[i][1]} surviving (e0,sizes) after explicit-size cycle test: {len(sv)}")
                if sv: real.append(i)
            fails = real
        verdict = "CLOSED" if not bad and not fails else ("OPEN(leaf >= 8)" if fails else "UNDECIDED")
        print(f"VERDICT {verdict} for L<= {a.maxl}")
        dp.finish(f"VERDICT {verdict} | leaves={len(leaves)} max={float(worst):.3f} bad={len(bad)}", ok=(verdict == "CLOSED"))

if __name__ == "__main__":
    main()

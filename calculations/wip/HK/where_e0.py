#!/usr/bin/env python3
"""For each survivor of exact_exempt (degraded copy), where can e0 sit?  variant -> edges -> cluster faces (with size, depth)."""
import collections, sys
import calculations.wip.HK.exact_exempt as X, calculations.wip.HK.exempt_cluster as ex, calculations.wip.HK.lit as lit
from calculations.wip.HK.omega_check import build
from calculations.wip.HK.slack_per_cluster import analyse

def face_map(sizes):
    """edge -> set of face indices (same gluing as omega_check.build)."""
    adj, s, t, Xs = build(sizes)
    m = len(sizes)
    par = {}
    def find(a):
        par.setdefault(a, a)
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    def union(a, b): par[find(a)] = find(b)
    Xv = [("x", i) for i in range(m + 1)]; Y = [("y", i) for i in range(m + 1)]
    inner = {}
    for i, sz in enumerate(sizes):
        if sz == 3: union(Y[i], Y[i + 1]); inner[i] = []
        else: inner[i] = [("q", i, j) for j in range(sz - 4)]
    for i, sz in enumerate(sizes):
        if sz == 3 and 0 < i < m - 1: union(inner[i - 1][-1], inner[i + 1][0])
    fm = collections.defaultdict(set)
    def add(a, b, f):
        a, b = find(a), find(b); fm[(min(a, b), max(a, b))].add(f)
    for i, sz in enumerate(sizes):
        add(Xv[i], Xv[i + 1], i); add(Xv[i], Y[i], i); add(Xv[i + 1], Y[i + 1], i)
        if sz != 3:
            chain = [Y[i]] + inner[i] + [Y[i + 1]]
            for a, b in zip(chain, chain[1:]): add(a, b, i)
    return fm

def where(name_star):
    base, j = name_star.split("*"); j = int(j)
    cd = ex.CLUSTER_DATA[ex.IDX[base]] if hasattr(ex, "IDX") else None
    from calculations.wip.HK.ilps_gemini import IDX, CLUSTER_DATA
    cd = [c for c in ex.base if c[0] == base][0]
    sz = ex.PSEUDO.get(base) or ex.parse(base)
    om_target = frozenset(ex.variants[base][j])
    full, res = analyse(sz); fm = face_map(sz)
    out = collections.Counter()
    for e, S in res.items():
        om = frozenset(S) if base in ex.PSEUDO else frozenset(cd[5]) & frozenset(S)
        if om != om_target: continue
        faces = tuple(sorted(fm[e]))
        out[tuple((f, sz[f]) for f in faces)] += 1
    return sz, out

if __name__ == "__main__":
    for k in (17, 19):
        cases = ({n: ex.augment(e) for n, e in lit.subcases("paper").items()} if k == 17 else
                 {"eq23": [({**{"(3,5)^8/3": 1}, **{s: 1 for s in ex.STAR["(3,5)^8/3"]}}, None, 1)]})
        used = collections.Counter(); ncl = collections.Counter()
        for name, extra in cases.items():
            surv, _ = X.run(k, extra, True)
            for T, c, vs in surv:
                st = [n for n in c if "*" in n][0]; used[st] += 1
        print(f"\n=== k={k}: degraded variants used by survivors, with possible e0 locations")
        agg = collections.defaultdict(set)
        for st, nsurv in sorted(used.items(), key=lambda t: -t[1]):
            sz, loc = where(st)
            base = st.split("*")[0]
            print(f"{st:20s} survivors={nsurv:3d} chain={sz} Omega'={sorted(ex.variants[base][int(st.split('*')[1])])}")
            for faces, cnt in loc.items():
                kind = "f-adjacent face (depth 1)" if all(sz_i is not None for _, sz_i in faces) else ""
                print(f"      edge on faces {list(faces)}  x{cnt}   [face index counted from f's path; depth 1 = chain face, in pseudoclusters the 2nd face is depth 2]")
                agg[base].add(faces)c:\Users\daven\Downloads\survivors_report.py c:\Users\daven\Downloads\exact_exempt.py c:\Users\daven\Downloads\exempt_cluster.py c:\Users\daven\Downloads\slack_per_cluster.py
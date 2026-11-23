#!/usr/bin/env python3
"""mkspec.py CLUSTER SEGIDX SIZE R OUT : spec for grow_root = cluster patch (geom.py geometry) + touching face f' (size SIZE) on segment SEGIDX.
dep = dual distance from the large face f (chain faces 1).  No exempt edge (E0 = -1 -1).  f-edges (P) and the f'-f edge are flagged (face across = f)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_v2 as A
from collections import Counter, defaultdict
 
def build_spec(name, segidx, s, R, out, INF=1000, fedge=None):
    cl = {n: (cp, sz) for n, cp, sz in A.clusters()}[name][0]
    segs = cl.segments(); tv = list(segs[segidx])
    nv = max(max(c) for _, _, c in cl.faces.values()) + 1
    te = [A.E(tv[i], tv[i+1]) for i in range(len(tv)-1)]
    outer_len = s - len(te); assert outer_len >= 1
    newv = list(range(nv, nv + outer_len - 1))
    fprime = tv + list(reversed(newv))               # cycle: tv[0..-1] then back through new vertices
    faces = [(fn, list(c)) for fn, (_, _, c) in cl.faces.items()] + [("f'", fprime)]
    efc = defaultdict(list)
    for fi, (_, c) in enumerate(faces):
        for a, b in zip(c, c[1:] + c[:1]): efc[A.E(a, b)].append(fi)
    assert all(len(v) <= 2 for v in efc.values()), "edge in >2 faces"
    n = nv + len(newv)
    deg = Counter()
    for e in efc: deg[e[0]] += 1; deg[e[1]] += 1
    assert max(deg.values()) <= 3, ("degree>3", [v for v in deg if deg[v] > 3])
    Pset = cl.Pedges
    flagged = set(Pset)
    first, last = tv[0] == cl.P[0], tv[-1] == cl.P[-1]
    path = [tv[-1]] + newv + [tv[0]]                   # outer path of f' from tv[-1] to tv[0]
    if fedge is not None: flagged.add(A.E(path[fedge], path[fedge+1]))
    if last: flagged.add(A.E(path[0], path[1]))
    if first: flagged.add(A.E(path[-2], path[-1]))
    # dual distance from f
    depth = {}
    for fi, (_, c) in enumerate(faces):
        es = {A.E(a, b) for a, b in zip(c, c[1:] + c[:1])}
        if es & flagged: depth[fi] = 1
    ch = True
    while ch:
        ch = False
        for fi, (_, c) in enumerate(faces):
            if fi in depth: continue
            es = {A.E(a, b) for a, b in zip(c, c[1:] + c[:1])}
            for gj, d in list(depth.items()):
                gs = {A.E(a, b) for a, b in zip(faces[gj][1], faces[gj][1][1:] + faces[gj][1][:1])}
                if es & gs: depth[fi] = d + 1; ch = True; break
    bedges = {e for e, v in efc.items() if len(v) == 1}
    adj = defaultdict(list)
    for a, b in bedges: adj[a].append(b); adj[b].append(a)
    assert all(len(v) == 2 for v in adj.values()), "boundary is not a simple cycle"
    start = cl.P[0]; B = [start]; prev = None; cur = start
    nxt = [w for w in adj[start] if A.E(start, w) in flagged][0]   # go along P first
    while True:
        B.append(nxt); prev, cur = cur, nxt
        if cur == start: break
        nxt = [w for w in adj[cur] if w != prev][0]
    B.pop(); assert len(B) == len(bedges)
    dep, flg = [], []
    for i in range(len(B)):
        a, b = B[i], B[(i+1) % len(B)]; e = A.E(a, b)
        f = e in flagged
        flg.append(1 if f else 0); dep.append(INF if f else depth[efc[e][0]])
    with open(out, "w") as fo:
        fo.write(f"{n} {len(efc)} {R}\n")
        for a, b in sorted(efc): fo.write(f"{a} {b}\n")
        fo.write(f"{len(B)}\n" + " ".join(map(str, B)) + "\n" + " ".join(map(str, dep)) + "\n" + " ".join(map(str, flg)) + "\n")
        fo.write("-1 -1\n" + f"{len(faces)}\n")
        for fi, (fn, c) in enumerate(faces): fo.write(f"{len(c)} {depth[fi]} " + " ".join(map(str, c)) + "\n")
    return n, depth
 
if __name__ == "__main__":
    name, segidx, s, R, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    print(build_spec(name, segidx, s, R, out))
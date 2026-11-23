#!/usr/bin/env python3
"""
mkpatch.py - geometry of a chain cluster for the rooted enumeration.
 
cluster(sizes): faces F_0..F_{m-1} adjacent to the large face f along P = x_0..x_m (f itself is NOT part of the patch; it is the "L" run).
Returns dict: n, edges, faces (list of vertex cycles, sizes), P (vertex ids), B (boundary cycle starting x_0 -> x_1 -> ... -> x_m -> ... back),
              Bin (inside face index for each boundary edge B[i]->B[i+1]), faceadj.
Spec file written by write_spec: see grow_root.cpp.
"""
import sys, collections
 
def cluster(sizes):
    m = len(sizes)
    par = {}
    def find(a):
        par.setdefault(a, a)
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    def union(a, b): par[find(a)] = find(b)
    X = [("x", i) for i in range(m + 1)]; Y = [("y", i) for i in range(m + 1)]
    inner = {}
    for i, s in enumerate(sizes):
        if s == 3: union(Y[i], Y[i + 1]); inner[i] = []
        else: inner[i] = [("q", i, j) for j in range(s - 4)]
    for i, s in enumerate(sizes):
        if s == 3 and 0 < i < m - 1: union(inner[i - 1][-1], inner[i + 1][0])
    ids = {}
    def vid(v):
        r = find(v)
        if r not in ids: ids[r] = len(ids)
        return ids[r]
    faces = []
    for i, s in enumerate(sizes):
        if s == 3: cyc = [vid(X[i]), vid(X[i + 1]), vid(Y[i])]
        else: cyc = [vid(X[i]), vid(X[i + 1]), vid(Y[i + 1])] + [vid(q) for q in reversed(inner[i])] + [vid(Y[i])]
        assert len(cyc) == s and len(set(cyc)) == s, (sizes, i, cyc)
        faces.append(cyc)
    edge_faces = collections.defaultdict(list)
    for fi, cyc in enumerate(faces):
        for a, b in zip(cyc, cyc[1:] + cyc[:1]): edge_faces[(min(a, b), max(a, b))].append(fi)
    n = len(ids)
    edges = sorted(edge_faces)
    adj = collections.defaultdict(list)
    for a, b in edges: adj[a].append(b); adj[b].append(a)
    assert all(len(adj[v]) in (2, 3) for v in range(n)), [(v, len(adj[v])) for v in range(n)]
    # boundary cycle
    bedges = {e for e, fs in edge_faces.items() if len(fs) == 1}
    P = [vid(x) for x in X]
    B = [P[0]]; prev = None; cur = P[0]
    nxt = P[1]
    while True:
        B.append(nxt); prev, cur = cur, nxt
        if cur == P[0]: break
        cands = [w for w in adj[cur] if (min(cur, w), max(cur, w)) in bedges and w != prev]
        assert len(cands) == 1, (sizes, cur, cands)
        nxt = cands[0]
    B.pop()
    assert len(B) == len(bedges), (sizes, len(B), len(bedges))
    Bin = [edge_faces[(min(a, b), max(a, b))][0] for a, b in zip(B, B[1:] + B[:1])]
    # face adjacency (share an edge) among cluster faces
    fadj = collections.defaultdict(set)
    for e, fs in edge_faces.items():
        if len(fs) == 2: fadj[fs[0]].add(fs[1]); fadj[fs[1]].add(fs[0])
    return dict(n=n, edges=edges, faces=faces, P=P, B=B, Bin=Bin, fadj=fadj, edge_faces=edge_faces, sizes=list(sizes))
 
def depths(cl, e0):
    """dual distance from the face(s) containing e0 (in the cluster; L adjacent to all chain faces, depth via L allowed)."""
    m = len(cl["sizes"]); fadj = {i: set(cl["fadj"][i]) for i in range(m)}
    L = m; fadj[L] = set(range(m))
    for i in range(m): fadj[i].add(L)
    seeds = list(cl["edge_faces"][e0])
    d = {s: 0 for s in seeds}; q = list(seeds)
    while q:
        f = q.pop(0)
        for g in fadj[f]:
            if g not in d: d[g] = d[f] + 1; q.append(g)
    return d
 
def write_spec(cl, e0, path, R, INF=1000):
    m = len(cl["sizes"]); d = depths(cl, e0)
    Pset = set((min(a, b), max(a, b)) for a, b in zip(cl["P"], cl["P"][1:]))
    B = cl["B"]; nb = len(B)
    dep = []; flg = []
    for i in range(nb):
        a, b = B[i], B[(i + 1) % nb]
        isP = (min(a, b), max(a, b)) in Pset
        flg.append(1 if isP else 0)
        dep.append(INF if isP else d[cl["Bin"][i]])
    with open(path, "w") as f:
        f.write(f"{cl['n']} {len(cl['edges'])} {R}\n")
        for a, b in cl["edges"]: f.write(f"{a} {b}\n")
        f.write(f"{nb}\n" + " ".join(map(str, B)) + "\n" + " ".join(map(str, dep)) + "\n" + " ".join(map(str, flg)) + "\n")
        f.write(f"{e0[0]} {e0[1]}\n")
        f.write(f"{m}\n")
        for i, cyc in enumerate(cl["faces"]): f.write(f"{len(cyc)} {d[i]} " + " ".join(map(str, cyc)) + "\n")
    return d
 
def all_e0(cl):
    """candidate e0 edges: every edge of the cluster that is not an edge of f (P edges)."""
    Pset = set((min(a, b), max(a, b)) for a, b in zip(cl["P"], cl["P"][1:]))
    return [e for e in cl["edges"] if e not in Pset]
 
if __name__ == "__main__":
    sizes = tuple(int(x) for x in sys.argv[1].split(","))
    cl = cluster(sizes)
    print("n", cl["n"], "edges", len(cl["edges"]), "P", cl["P"], "B", cl["B"])
    print("candidate e0:", all_e0(cl))
    for e in all_e0(cl)[:3]: print(e, depths(cl, e))
 
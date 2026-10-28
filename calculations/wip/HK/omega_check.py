#!/usr/bin/env python3
"""
Independent check of Lemma 4.1 / Appendix 7 for chain clusters.

A chain cluster of type (s_1,...,s_m) is the union of m faces F_i adjacent to the face f along the
consecutive edges x_i x_{i+1} of a path P = x_1..x_{m+1} on f.  We build the plane graph H = union of the F_i
purely from the face sizes (cubicity forces the gluing), then
   Omega* = { |C| - |f| : C a cycle of f u H that contains all of f outside P },
i.e. the set of extensions of f by detours through the cluster.  Lengths do not depend on |f|.
"""
import re, sys, itertools
from calculations.wip.HK.ilps import CLUSTER_DATA, NAMES

def build(sizes):
    m = len(sizes)
    par = {}
    def find(a):
        par.setdefault(a, a)
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    def union(a, b): par[find(a)] = find(b)
    X = [("x", i) for i in range(m + 1)]
    Y = [("y", i) for i in range(m + 1)]          # y_i for face i (0-based), y_{i+1} = Y[i+1]
    inner = {}                                    # inner[i] = list of internal vertices of face i
    for i, s in enumerate(sizes):
        if s == 3:
            union(Y[i], Y[i + 1]); inner[i] = []
        else:
            inner[i] = [("q", i, j) for j in range(s - 4)]
    # 3-face with faces on both sides: last internal of face i-1 == first internal of face i+1
    for i, s in enumerate(sizes):
        if s == 3 and 0 < i < m - 1:
            union(inner[i - 1][-1], inner[i + 1][0])
    edges = set()
    def add(a, b):
        a, b = find(a), find(b)
        assert a != b
        edges.add((min(a, b), max(a, b)))
    for i in range(m):
        add(X[i], X[i + 1]); add(X[i], Y[i]); add(X[i + 1], Y[i + 1])
        chain = [Y[i]] + inner[i] + [Y[i + 1]]
        if sizes[i] != 3:
            for a, b in zip(chain, chain[1:]): add(a, b)
    adj = {}
    for a, b in edges:
        adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    return adj, find(X[0]), find(X[m]), [find(x) for x in X]

def omega(sizes):
    adj, s, t, Xs = build(sizes)
    m = len(sizes)
    ext = set()
    path = [s]; seen = {s}
    def dfs(v):
        if v == t:
            ext.add(len(path) - (m + 1)); return
        for w in adj[v]:
            if w not in seen:
                seen.add(w); path.append(w); dfs(w); path.pop(); seen.discard(w)
    dfs(s)
    degs = sorted(set(len(adj[v]) for v in adj))
    return ext, degs, adj

def parse(name):
    mo = re.match(r"^\(([\d,]+)\)(\^[\d/]+)?$", name)
    return tuple(int(x) for x in mo.group(1).split(",")) if mo else None

if __name__ == "__main__":
    bad = 0
    print(f"{'type':20s} {'|P| tab/real':>12s}  {'Omega table':32s} {'Omega computed':32s} status")
    seen = set()
    for cd in CLUSTER_DATA:
        sizes = parse(cd[0])
        if sizes is None or sizes in seen: continue
        seen.add(sizes)
        ext, degs, adj = omega(sizes)
        tab = sorted(cd[5]); real = sorted(ext)
        p_real = len(sizes) + 1
        st = "ok" if tab == real and cd[1] == p_real else "MISMATCH"
        if st != "ok": bad += 1
        print(f"{str(sizes):20s} {cd[1]:>5d}/{p_real:<5d}  {str(tab):32s} {str(real):32s} {st}")
    print("\nmismatches:", bad)

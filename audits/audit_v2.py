#!/usr/bin/env python3
"""audit_v2.py -- HK 3.11(1.i) [7 T1 clusters] and 3.13(i) [(6^_3_6)] with patch geometry taken from geom.py
(identified roof vertices at 3-faces, ear apex identified with roof vertex of neighbour) instead of hand-built patches.
For each single-segment (and multi-segment) touch path and f' size, finds dyadic certificates W within the patch.
Every non-certified case gets a classified reason."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import combinations
from collections import Counter
import geomlite as G

DYADIC = {4, 8, 16, 32, 64}
T1 = ["(9,3,5,3)", "(3,9,3,5,3)", "(3,9,5^3,3)", "(9,3,5^3)", "(3,9,3,5^3)",
      "(5^3,3,9,3,5^3)", "(5^3,3,9,5,9,3,5^3)"]

def E(a, b): return (a, b) if a < b else (b, a)

class Patch:
    def __init__(self, name, g):
        self.name = name
        self.faces = {}
        for i, cyc in enumerate(g["faces"]):
            self.faces[f"F{i}({len(cyc)})"] = ({E(a, b) for a, b in zip(cyc, cyc[1:] + cyc[:1])}, len(cyc), cyc)
        self.P = g["P"]
        self.Pedges = {E(a, b) for a, b in zip(self.P, self.P[1:])}
        self.deg = Counter()
        cnt = Counter()
        for fe, _, _ in self.faces.values():
            for e in fe: cnt[e] += 1
        for e in cnt:
            self.deg[e[0]] += 1; self.deg[e[1]] += 1
        assert all(c <= 2 for c in cnt.values())
        # dual distance from f
        self.dist = {}
        for fn, (fe, _, _) in self.faces.items():
            if fe & self.Pedges: self.dist[fn] = 1
        ch = True
        while ch:
            ch = False
            for fn, (fe, _, _) in self.faces.items():
                if fn in self.dist: continue
                for gn, (ge, _, _) in self.faces.items():
                    if gn in self.dist and fe & ge:
                        self.dist[fn] = self.dist[gn] + 1; ch = True; break
        self.outer = {e for e, c in cnt.items() if c == 1 and e not in self.Pedges}

    def segments(self):
        adj = {}
        for u, v in self.outer:
            adj.setdefault(u, []).append(v); adj.setdefault(v, []).append(u)
        ends = [v for v in adj if len(adj[v]) == 1]
        assert set(ends) == {self.P[0], self.P[-1]}, (self.name, ends, self.P)
        walk = [self.P[0]]; prev = None; cur = self.P[0]
        while True:
            nx = [w for w in adj[cur] if w != prev]
            if not nx: break
            prev, cur = cur, nx[0]; walk.append(cur)
        assert len(walk) == len(self.outer) + 1, "outer boundary is not a single path"
        cuts = [i for i, v in enumerate(walk) if i in (0, len(walk) - 1) or self.deg[v] == 2]
        return [walk[cuts[k]:cuts[k + 1] + 1] for k in range(len(cuts) - 1)]

    def reason_impossible(self, tv, s):
        te = {E(tv[i], tv[i + 1]) for i in range(len(tv) - 1)}
        if any(self.deg[v] == 2 for v in tv[1:-1]):
            return "interior_deg2 (f' would swallow a forced pendant edge)"
        if s <= len(te) + 1: return "too_small"
        for fn, (fe, sz, _) in self.faces.items():
            sh = len(te & fe)
            if sh >= 2: return f"lemma_1.3 ({fn} shares {sh})"
            if sh == 1 and s == sz and s in (3, 5, 9): return f"cor_2.3 (f' & {fn})"
        return None

    def cert(self, tv, s, dist_fp):
        te = {E(tv[i], tv[i + 1]) for i in range(len(tv) - 1)}
        outer_len = s - len(te)
        us, ue = tv[0], tv[-1]
        fn_ = list(self.faces)
        best = None
        for r in range(1, len(fn_) + 1):
            for sub in combinations(fn_, r):
                sym = set(te); md = dist_fp
                for fn in sub:
                    sym ^= self.faces[fn][0]; md = max(md, self.dist[fn])
                L = len(sym) + outer_len
                if L not in DYADIC: continue
                d = Counter()
                for a, b in sym: d[a] += 1; d[b] += 1
                if any(v in d for v in tv[1:-1]): continue
                if d.get(us) != 1 or d.get(ue) != 1: continue
                if any(c != 2 for v, c in d.items() if v not in (us, ue)): continue
                adj = {}
                for a, b in sym: adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
                cur, prev, seen = us, None, {us}
                while cur != ue:
                    nx = [w for w in adj[cur] if w != prev]
                    if not nx: break
                    prev, cur = cur, nx[0]; seen.add(cur)
                if cur != ue or len(seen) != len(d): continue
                cand = (md, len(sub), L, list(sub) + [f"f'({s})"])
                if best is None or cand[:3] < best[:3]: best = cand
        return best

def clusters():
    out = []
    for n in T1:
        out.append((n, Patch(n, G.build(G.parse(n))), (5, 6, 9)))
    for n, (rest, cap) in G.STACK.items():
        out.append((n, Patch(n, G.build({"pre": [], "rest": rest, "cap": cap})), (3, 5, 6)))
    return out

def main():
    unresolved, imp, rho = [], [], {}
    for name, cp, sizes in clusters():
        segs = cp.segments()
        print("=" * 100)
        print(f"{name}: |V|={len({v for e in cp.outer for v in e} | set(cp.P))} faces={list(cp.faces)}  dist={cp.dist}")
        print("   segments:", segs)
        for k in (1, 2, 3):
            for i in range(len(segs) - k + 1):
                tv = list(segs[i])
                for j in range(1, k): tv += segs[i + j][1:]
                dfp = 1 if (i == 0 or i + k == len(segs)) else 2
                for s in sizes:
                    r = cp.reason_impossible(tv, s)
                    if r: imp.append((name, k, s, r)); continue
                    c = cp.cert(tv, s, dfp)
                    if c:
                        rho[name] = max(rho.get(name, 0), c[0])
                        print(f"  {k}-seg |f'|={s} {tv}: {c[2]}-cycle W={c[3]} rho={c[0]}"); continue
                    unresolved.append((name, k, s, tv))
                    print(f"  {k}-seg |f'|={s} {tv}: UNRESOLVED")
    print("=" * 100)
    print("max rho:", rho)
    print("impossible:", len(imp), dict(Counter(r.split(" ")[0] for *_, r in imp)))
    print("unresolved:", len(unresolved), dict(Counter((u[0]) for u in unresolved)))
    for u in unresolved: print("  ", u)

if __name__ == "__main__":
    main()
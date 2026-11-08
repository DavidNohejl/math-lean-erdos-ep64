#!/usr/bin/env python3
"""
audit_311_313.py

Mechanical verifier and certificate table generator for:
  1. HK Lemma 3.11(1.i): All 7 cluster types in T1:
     (9,3,5,3), (3,9,3,5,3), (3,9,5^3,3), (9,3,5^3),
     (3,9,3,5^3), (5^3,3,9,3,5^3), (5^3,3,9,5,9,3,5^3)
  2. HK Lemma 3.13(i): Cluster (6^_3_6)

For each cluster c1, constructs the exact planar cubic patch on base face f,
identifies all unsaturated (deg 2) boundary vertices, enumerates contiguous
forced cubic attachment paths P_touch (1, 2, or 3 segments along partial c1),
and finds minimal dyadic cycle certificates W subseteq F(c1) cup {f'}
along with their maximum dual distance rho(W) from f.
"""

from itertools import combinations

DYADIC = {4, 8, 16, 32}

class ClusterPatch:
    def __init__(self, name, pi_f_extensions=()):
        self.name = name
        self.faces = {}       # fname -> (set of edges, dist_from_f, size)
        self.edges = set()
        self.deg = {}         # vertex -> degree in patch
        self.f_edges = set()  # edges belonging to base face f
        self.f_verts = set()  # vertices on base face f
        self.pi_f_ext = set(pi_f_extensions) # (side, size) -> new cluster name

    def add_edge(self, u, v):
        e = tuple(sorted((u, v)))
        if e not in self.edges:
            self.edges.add(e)
            self.deg[u] = self.deg.get(u, 0) + 1
            self.deg[v] = self.deg.get(v, 0) + 1
        return e

    def add_face(self, fname, verts, dist, f_edge_pairs=()):
        f_edges = set()
        k = len(verts)
        for i in range(k):
            e = self.add_edge(verts[i], verts[(i + 1) % k])
            f_edges.add(e)
        self.faces[fname] = (f_edges, dist, k)
        for u, v in f_edge_pairs:
            e = tuple(sorted((u, v)))
            self.f_edges.add(e)
            self.f_verts.add(u)
            self.f_verts.add(v)

    def get_outer_boundary_walk(self):
        """
        Extracts the ordered outer boundary walk of c1 (excluding edges on f)
        from left endpoint on f to right endpoint on f, split into elementary
        forced cubic segments between unsaturated (deg 2) vertices.
        """
        edge_cnt = {e: 0 for e in self.edges}
        for _, (f_edges, _, _) in self.faces.items():
            for e in f_edges:
                edge_cnt[e] += 1
        outer_edges = {e for e, c in edge_cnt.items() if c == 1 and e not in self.f_edges}

        adj = {}
        for u, v in outer_edges:
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)

        # Find endpoints on f that have outer edges
        starts = [v for v in adj if len(adj[v]) == 1]
        start_v = sorted(starts)[0]

        # Walk the entire outer perimeter from start_v to end_v
        walk = [start_v]
        curr = start_v
        prev = None
        while True:
            nxts = [w for w in adj[curr] if w != prev]
            if not nxts:
                break
            nxt = nxts[0]
            walk.append(nxt)
            prev, curr = curr, nxt

        # Split walk at unsaturated vertices (deg == 2 in c1, or endpoints on f)
        cut_indices = [
            i for i, v in enumerate(walk)
            if i == 0 or i == len(walk) - 1 or self.deg[v] == 2
        ]
        segments = []
        for idx in range(len(cut_indices) - 1):
            seg = walk[cut_indices[idx]:cut_indices[idx + 1] + 1]
            segments.append(seg)
        return segments

    def find_dyadic_cert(self, touch_verts, f_prime_size, dist_fp):
        """
        Given a contiguous attachment path `touch_verts` along \partial c1
        and an external face f' of size `f_prime_size`, searches all subsets
        W_sub \subseteq F(c1) for a simple cycle of length in {4, 8, 16, 32}
        formed by (\bigoplus_{h \in W_sub} E(h)) \oplus E(f').
        """
        touch_edges = {
            tuple(sorted((touch_verts[i], touch_verts[i + 1])))
            for i in range(len(touch_verts) - 1)
        }
        if f_prime_size <= len(touch_edges) + 1:
            return None  # Face too small to span touch_edges as a simple cycle

        fp_outer_len = f_prime_size - len(touch_edges)
        u_start, u_end = touch_verts[0], touch_verts[-1]
        fnames = list(self.faces.keys())
        certs = []

        for r in range(1, len(fnames) + 1):
            for sub in combinations(fnames, r):
                sym = set(touch_edges)
                max_d = dist_fp
                for fn in sub:
                    fe, d, _ = self.faces[fn]
                    sym ^= fe
                    max_d = max(max_d, d)

                c_len = len(sym) + fp_outer_len
                if c_len not in DYADIC:
                    continue

                # Verify sym is a single simple path from u_start to u_end
                # disjoint from internal vertices of touch_verts
                deg_s = {}
                for u, v in sym:
                    deg_s[u] = deg_s.get(u, 0) + 1
                    deg_s[v] = deg_s.get(v, 0) + 1
                internal_touch = set(touch_verts[1:-1])
                if any(v in deg_s for v in internal_touch):
                    continue
                if deg_s.get(u_start, 0) == 1 and deg_s.get(u_end, 0) == 1:
                    if all(d == 2 for v, d in deg_s.items() if v not in (u_start, u_end)):
                        # Check connectedness of sym path
                        curr, prev = u_start, None
                        visited = {curr}
                        s_adj = {}
                        for a, b in sym:
                            s_adj.setdefault(a, []).append(b)
                            s_adj.setdefault(b, []).append(a)
                        while curr != u_end:
                            nxts = [w for w in s_adj.get(curr, []) if w != prev]
                            if not nxts:
                                break
                            prev, curr = curr, nxts[0]
                            visited.add(curr)
                        if curr == u_end and len(visited) == len(deg_s):
                            certs.append((c_len, list(sub) + [f"f'({f_prime_size})"], max_d))

        if not certs:
            return None
        return min(certs, key=lambda x: (x[2], len(x[1]), x[0]))


def build_chain_cluster(name, spec, pi_f_ext=()):
    """
    Constructs any chain/ear cluster from a compact face specification list:
      spec = [("f1", 9), ("f2", 3), ("f3", 5, "ear"), ...]
    """
    p = ClusterPatch(name, pi_f_extensions=pi_f_ext)
    for i, item in enumerate(spec):
        fname, sz = item[0], item[1]
        has_ear = len(item) > 2 and item[2] == "ear"
        xL, xR = f"x{i+1}", f"x{i+2}"
        yL, yR = f"y{i+1}", f"y{i+2}"

        if sz == 3:
            # Triangle on f shares spoke top vertex yL == yR
            # We alias yR to yL by naming internal roof vertex yL
            verts = [xL, xR, yL]
            p.add_face(fname, verts, dist=1, f_edge_pairs=[(xL, xR)])
            # Relabel y_{i+2} to y_{i+1} for the next face's shared spoke
            y_shared = yL
        else:
            roof_cnt = sz - 4
            roof = [f"{fname}_r{j}" for j in range(1, roof_cnt + 1)]
            verts = [xL, xR, yR] + list(reversed(roof)) + [yL]
            p.add_face(fname, verts, dist=1, f_edge_pairs=[(xL, xR)])
            if has_ear:
                # 5^3 ear is a 3-face glued on the roof edge (roof[0], yR) at dist 2
                ear_v = f"{fname}_ear_w"
                p.add_face(f"{fname}_ear(3)", [roof[0], yR, ear_v], dist=2)
    return p


def build_t1_and_313_clusters():
    """Builds all 7 T1 clusters with exact spoke sharing plus (6^_3_6)."""
    clusters = []

    def make_custom(name, face_defs, ext=()):
        cp = ClusterPatch(name, pi_f_extensions=ext)
        for fn, verts, d, fe in face_defs:
            cp.add_face(fn, verts, d, fe)
        return cp

    # 1. (9,3,5,3)
    clusters.append(make_custom("(9,3,5,3)", [
        ("f1(9)", ["x1","x2","y2","a1","a2","a3","a4","a5","y1"], 1, [("x1","x2")]),
        ("f2(3)", ["x2","x3","y2"], 1, [("x2","x3")]),
        ("f3(5)", ["x3","x4","y4","b1","y2"], 1, [("x3","x4")]),
        ("f4(3)", ["x4","x5","y4"], 1, [("x4","x5")]),
    ], ext=[("L", 3, "(3,9,3,5,3)"), ("L", 5, "(5,9,3,5,3)*")]))

    # 2. (3,9,3,5,3)
    clusters.append(make_custom("(3,9,3,5,3)", [
        ("f0(3)", ["x0","x1","y1"], 1, [("x0","x1")]),
        ("f1(9)", ["x1","x2","y2","a1","a2","a3","a4","a5","y1"], 1, [("x1","x2")]),
        ("f2(3)", ["x2","x3","y2"], 1, [("x2","x3")]),
        ("f3(5)", ["x3","x4","y4","b1","y2"], 1, [("x3","x4")]),
        ("f4(3)", ["x4","x5","y4"], 1, [("x4","x5")]),
    ], ext=[("L", 5, "(5,3,9,3,5,3)*")]))

    # 3. (3,9,5^3,3)
    clusters.append(make_custom("(3,9,5^3,3)", [
        ("f0(3)", ["x0","x1","y1"], 1, [("x0","x1")]),
        ("f1(9)", ["x1","x2","y2","a1","a2","a3","a4","a5","y1"], 1, [("x1","x2")]),
        ("f2(5)", ["x2","x3","y3","b1","y2"], 1, [("x2","x3")]),
        ("f2_ear(3)", ["y2","b1","w1"], 2, []),
        ("f3(3)", ["x3","x4","y3"], 1, [("x3","x4")]),
    ]))

    # 4. (9,3,5^3)
    clusters.append(make_custom("(9,3,5^3)", [
        ("f1(9)", ["x1","x2","y2","a1","a2","a3","a4","a5","y1"], 1, [("x1","x2")]),
        ("f2(3)", ["x2","x3","y2"], 1, [("x2","x3")]),
        ("f3(5)", ["x3","x4","y4","b1","y2"], 1, [("x3","x4")]),
        ("f4_ear(3)", ["b1","y4","w1"], 2, []),
    ], ext=[("L", 3, "(3,9,3,5^3)"), ("L", 5, "(5,9,3,5^3)")]))

    # 5. (3,9,3,5^3)
    clusters.append(make_custom("(3,9,3,5^3)", [
        ("f0(3)", ["x0","x1","y1"], 1, [("x0","x1")]),
        ("f1(9)", ["x1","x2","y2","a1","a2","a3","a4","a5","y1"], 1, [("x1","x2")]),
        ("f2(3)", ["x2","x3","y2"], 1, [("x2","x3")]),
        ("f3(5)", ["x3","x4","y4","b1","y2"], 1, [("x3","x4")]),
        ("f4_ear(3)", ["b1","y4","w1"], 2, []),
    ], ext=[("L", 5, "(5,3,9,3,5^3)")]))

    # 6. (5^3,3,9,3,5^3)
    clusters.append(make_custom("(5^3,3,9,3,5^3)", [
        ("fL(5)", ["x0","x1","y1","bL","y0"], 1, [("x0","x1")]),
        ("fL_ear(3)", ["y0","bL","wL"], 2, []),
        ("f0(3)", ["x1","x2","y1"], 1, [("x1","x2")]),
        ("f1(9)", ["x2","x3","y3","a1","a2","a3","a4","a5","y1"], 1, [("x2","x3")]),
        ("f2(3)", ["x3","x4","y3"], 1, [("x3","x4")]),
        ("f3(5)", ["x4","x5","y5","bR","y3"], 1, [("x4","x5")]),
        ("fR_ear(3)", ["bR","y5","wR"], 2, []),
    ]))

    # 7. (5^3,3,9,5,9,3,5^3)
    clusters.append(make_custom("(5^3,3,9,5,9,3,5^3)", [
        ("fL(5)", ["x0","x1","y1","bL","y0"], 1, [("x0","x1")]),
        ("fL_ear(3)", ["y0","bL","wL"], 2, []),
        ("f0(3)", ["x1","x2","y1"], 1, [("x1","x2")]),
        ("f1(9)", ["x2","x3","y3","a1","a2","a3","a4","a5","y1"], 1, [("x2","x3")]),
        ("fM(5)", ["x3","x4","y4","bM","y3"], 1, [("x3","x4")]),
        ("f2(9)", ["x4","x5","y5","c1","c2","c3","c4","c5","y4"], 1, [("x4","x5")]),
        ("f3(3)", ["x5","x6","y5"], 1, [("x5","x6")]),
        ("fR(5)", ["x6","x7","y7","bR","y5"], 1, [("x6","x7")]),
        ("fR_ear(3)", ["bR","y7","wR"], 2, []),
    ]))

    # 8. Lemma 3.13(i): (6^_3_6)
    clusters.append(make_custom("(6^_3_6)", [
        ("f1(6)", ["x1","x2","y2","u1","p1","y1"], 1, [("x1","x2")]),
        ("f2(6)", ["x2","x3","y3","p2","u2","y2"], 1, [("x2","x3")]),
        ("f3_bridge(3)", ["y2","u2","u1"], 2, []),
        ("f4_upper(6)", ["u1","u2","p2","q2","q1","p1"], 2, []),
    ], ext=[("L", 5, "(5,6^_3_6)"), ("R", 5, "(6^_3_6,5)")]))

    return clusters


def audit_all():
    clusters = build_t1_and_313_clusters()
    unresolved = []          # <-- new
    max_rho = {}             # <-- new, optional: worst rho per cluster
    for cp in clusters:
        segs = cp.get_outer_boundary_walk()
        print("=" * 96)
        print(f"CLUSTER {cp.name}  |  Faces: {list(cp.faces.keys())}  |  Outer Forced Segments: {len(segs)}")
        print("-" * 96)
        print(f"{'Span':<7} | {'f_prime':<7} | {'Attachment Path P_touch':<28} | {'Certificate / Elimination Rule':<38} | {'Max Dist'}")
        print("-" * 96)

        # Audit contiguous multi-segment attachments (k_seg = 1, 2, 3)
        for k_seg in (1, 2, 3):
            for i in range(len(segs) - k_seg + 1):
                merged = list(segs[i])
                for j in range(1, k_seg):
                    merged.extend(segs[i + j][1:])

                touches_L = (i == 0)
                touches_R = (i + k_seg == len(segs))
                dist_fp = 1 if (touches_L or touches_R) else 2

                sizes = (3, 5, 6) if cp.name == "(6^_3_6)" else (5, 6, 9)
                for s in sizes:
                    cert = cp.find_dyadic_cert(merged, s, dist_fp)
                    if cert:
                        c_len, w_faces, rho = cert
                        max_rho[cp.name] = max(max_rho.get(cp.name, 0), rho)
                        rule = f"[B/U] {c_len}-cycle W={w_faces}"
                        print(f"{k_seg}-seg   | |f'|={s:<2} | {str(merged):<28} | {rule:<38} | rho = {rho}")
                        continue

                    ext_match = []
                    if k_seg == 1 and (touches_L or touches_R):
                        side = "L" if touches_L else "R"
                        ext_match = [t for (sd, sz, t) in cp.pi_f_ext if sd == side and sz == s]
                    if ext_match:
                        rule = f"[STRUCT] Pi_f max -> {ext_match[0]}"
                        print(f"{k_seg}-seg   | |f'|={s:<2} | {str(merged):<28} | {rule:<38} | rho = 1")
                        continue

                    # neither a cycle certificate nor a Pi_f extension
                    unresolved.append((cp.name, k_seg, s, merged))
                    print(f"{k_seg}-seg   | |f'|={s:<2} | {str(merged):<28} | {'UNRESOLVED':<38} | rho = ?")
    print("=" * 96)
    print("max rho per cluster:", max_rho)
    if unresolved:
        print(f"UNRESOLVED: {len(unresolved)} cases")
        for u in unresolved:
            print("  ", u)
        raise SystemExit(1)
    print("ALL touching cases resolved")

if __name__ == "__main__":
    audit_all()
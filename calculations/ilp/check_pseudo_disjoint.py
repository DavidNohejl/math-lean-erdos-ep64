#!/usr/bin/env python3
"""
check_pseudo_disjoint.py - Exhaustive planar gluing verifier for pseudocluster disjointness
at k in {17, 18} (and 19), covering both Case 1 (r2 = 0) and Case 2 (r2 >= 1, incl. separating 3-cuts).

Checks:
  1. Built-in sanity tests against HK Lemma 3.14.
  2. Exact D_k(T) sets for T in {(3)^3/2 -> (3,9), (3)^7/5 -> (3,10), (3,5)^8/3 -> (9,3,5)}
     against all c2 in S_F (with (5,9,3,5^3) represented by its (9,3,5^3) sub-cluster).
"""
from collections import defaultdict

POW = frozenset({4, 8, 16, 32})

# Verified §8.3 face lists (Figure 2 & Figure 3) for all S_F cluster types
SF_PATCHES = {
    "(3)": ((0, 2), [(0, 2, 1)]),
    "(3,5)": ((0, 1, 4), [(0, 1, 2), (1, 4, 5, 3, 2)]),
    "(3,5,3)": ((0, 1, 4, 6), [(0, 1, 2), (4, 6, 5), (1, 4, 5, 3, 2)]),
    "(6,3,6)": ((0, 3, 6, 8), [(3, 6, 4), (0, 3, 4, 5, 2, 1), (6, 8, 9, 7, 5, 4)]),
    "(6,3,6,5)": ((0, 3, 6, 8, 11), [(3, 6, 4), (8, 11, 12, 10, 9), (0, 3, 4, 5, 2, 1), (6, 8, 9, 7, 5, 4)]),
    "(3,6,6,3)": ((0, 1, 5, 9, 11), [(0, 1, 2), (9, 11, 10), (1, 5, 6, 4, 3, 2), (5, 9, 10, 8, 7, 6)]),
    "(3,5,6,3)": ((0, 1, 4, 8, 10), [(0, 1, 2), (8, 10, 9), (1, 4, 5, 3, 2), (4, 8, 9, 7, 6, 5)]),
    "(6,3,6,6,3)": ((0, 3, 6, 8, 12, 14), [(3, 6, 4), (12, 14, 13), (0, 3, 4, 5, 2, 1), (6, 8, 9, 7, 5, 4), (8, 12, 13, 11, 10, 9)]),
    "(6,3,6,5,3)": ((0, 3, 6, 8, 11, 13), [(3, 6, 4), (11, 13, 12), (8, 11, 12, 10, 9), (0, 3, 4, 5, 2, 1), (6, 8, 9, 7, 5, 4)]),
    "(3,6)": ((0, 1, 5), [(0, 1, 2), (1, 5, 6, 4, 3, 2)]),
    "(3,6,5)": ((0, 1, 5, 8), [(0, 1, 2), (5, 8, 9, 7, 6), (1, 5, 6, 4, 3, 2)]),
    "(9,3,5,3)": ((0, 5, 9, 10, 12), [(5, 9, 7), (10, 12, 11), (9, 10, 11, 8, 7), (0, 5, 7, 8, 6, 4, 3, 2, 1)]),
    "(3,9,3,5,3)": ((0, 1, 6, 10, 11, 13), [(0, 1, 2), (6, 10, 8), (11, 13, 12), (10, 11, 12, 9, 8), (1, 6, 8, 9, 7, 5, 4, 3, 2)]),
    "(3,9,3,5)": ((0, 1, 6, 10, 11), [(0, 1, 2), (6, 10, 8), (10, 11, 12, 9, 8), (1, 6, 8, 9, 7, 5, 4, 3, 2)]),
    "(5,3,9,3,5)": ((0, 2, 5, 9, 12, 13), [(2, 5, 3), (9, 12, 10), (0, 2, 3, 4, 1), (12, 13, 14, 11, 10), (5, 9, 10, 11, 8, 7, 6, 4, 3)]),
    "(3,6,6,3,6,6,3)": ((0, 1, 5, 8, 11, 13, 17, 19), [(0, 1, 2), (8, 11, 9), (17, 19, 18), (1, 5, 6, 4, 3, 2), (5, 8, 9, 10, 7, 6), (11, 13, 14, 12, 10, 9), (13, 17, 18, 16, 15, 14)]),
    "(3,6,5,6,3)": ((0, 1, 5, 8, 12, 14), [(0, 1, 2), (12, 14, 13), (5, 8, 9, 7, 6), (1, 5, 6, 4, 3, 2), (8, 12, 13, 11, 10, 9)]),
    "(9,3,6)": ((0, 5, 9, 11), [(5, 9, 7), (9, 11, 12, 10, 8, 7), (0, 5, 7, 8, 6, 4, 3, 2, 1)]),
    "(3,9,3,6)": ((0, 1, 6, 10, 12), [(0, 1, 2), (6, 10, 8), (10, 12, 13, 11, 9, 8), (1, 6, 8, 9, 7, 5, 4, 3, 2)]),
    "(3,5^3)": ((0, 2, 4), [(0, 2, 1), (3, 5, 6), (2, 4, 5, 3, 1)]),
    "(6^_3_6,5,3)": ((0, 5, 10, 12, 15), [(4, 6, 7), (12, 15, 13), (11, 10, 12, 13, 14), (0, 5, 6, 4, 2, 1), (2, 4, 7, 8, 9, 3), (5, 10, 11, 8, 7, 6)]),
    "(6^_3_6,6,3)": ((0, 5, 10, 13, 16), [(4, 6, 7), (13, 16, 14), (0, 5, 6, 4, 2, 1), (2, 4, 7, 8, 9, 3), (5, 10, 11, 8, 7, 6), (11, 10, 13, 14, 15, 12)]),
    "(9,3,5^3)": ((0, 5, 7, 9), [(5, 7, 6), (8, 10, 11), (7, 9, 10, 8, 6), (0, 5, 6, 8, 11, 4, 3, 2, 1)]),
    "(3,9,3,5^3)": ((0, 1, 6, 8, 10), [(0, 1, 2), (6, 8, 7), (9, 11, 12), (8, 10, 11, 9, 7), (1, 6, 7, 9, 12, 5, 4, 3, 2)]),
    "(5,3,9,3,5^3)": ((0, 2, 3, 8, 10, 12), [(2, 3, 4), (8, 10, 9), (11, 13, 14), (0, 2, 4, 5, 1), (10, 12, 13, 11, 9), (3, 8, 9, 11, 14, 7, 6, 5, 4)]),
    "(5^3,3,9,3,5^3)": ((0, 2, 3, 8, 10, 12), [(1, 5, 6), (2, 3, 4), (8, 10, 9), (11, 13, 14), (0, 2, 4, 5, 1), (10, 12, 13, 11, 9), (3, 8, 9, 11, 14, 7, 6, 5, 4)]),
    "(9,5^3,3)": ((0, 6, 10, 12), [(8, 7, 9), (10, 12, 11), (6, 10, 11, 9, 7), (0, 6, 7, 8, 5, 4, 3, 2, 1)]),
    "(3,9,5^3,3)": ((0, 1, 7, 11, 13), [(0, 1, 2), (9, 8, 10), (11, 13, 12), (7, 11, 12, 10, 8), (1, 7, 8, 9, 6, 5, 4, 3, 2)]),
    "(5^3,3,9,5,9,3,5^3)": ((0, 4, 6, 8, 13, 18, 20, 22), [(2, 1, 3), (4, 6, 5), (18, 20, 19), (21, 23, 24), (0, 4, 5, 3, 1), (8, 13, 14, 12, 9), (20, 22, 23, 21, 19), (6, 8, 9, 10, 11, 7, 2, 3, 5), (13, 18, 19, 21, 24, 17, 16, 15, 14)]),
}

# Pseudoclusters: (P, faces, base_face_indices, g_face_index)
# P[0]->P[1] is the edge of g on f; base faces sit to the right (toward P[-1]).
PSEUDOS = {
    "(3,9)": ((0, 1, 2), [(1, 2, 3), (0, 1, 3, 4, 5, 6, 7, 8, 9)], {0}, 1),
    "(3,10)": ((0, 1, 2), [(1, 2, 3), (0, 1, 3, 4, 5, 6, 7, 8, 9, 10)], {0}, 1),
    "(9,3,5)": ((0, 1, 2, 3), [(1, 2, 4), (2, 3, 6, 5, 4), (0, 1, 4, 5, 7, 8, 9, 10, 11)], {0, 1}, 2),
    "(5)": ((0, 3), [(0, 3, 4, 2, 1)], set(), 0),
    "(3,9,3)": ((0, 1, 2, 3), [(0, 1, 10), (1, 2, 11, 9, 8, 7, 6, 5, 10), (2, 3, 11)], {0, 2}, 1),
}


def _e(u, v):
    return (u, v) if u < v else (v, u)


def parse_patch(P, faces, reverse=False):
    """Verify consistent CCW orientation and extract outer path O(c) from P[-1] to P[0]."""
    if reverse:
        P = P[::-1]
        faces = [cyc[::-1] for cyc in faces]
    dir_e = {}
    edges = set()
    for fi, cyc in enumerate(faces):
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            assert (a, b) not in dir_e, f"Inconsistent orientation on {(a, b)}"
            dir_e[(a, b)] = fi
            edges.add(_e(a, b))
    p_dir = {(P[i], P[i + 1]) for i in range(len(P) - 1)}
    for pe in p_dir:
        assert pe in dir_e, f"Base edge {pe} not forward"
    nxt = {}
    for (a, b), fi in dir_e.items():
        if (b, a) not in dir_e and (a, b) not in p_dir:
            assert a not in nxt, f"Non-simple outer boundary at {a}"
            nxt[a] = (b, fi)
    # Walk outer boundary from P[-1] to P[0]
    outer_v = [P[-1]]
    outer_f = []
    cur = P[-1]
    while cur != P[0]:
        b, fi = nxt[cur]
        outer_v.append(b)
        outer_f.append(fi)
        cur = b
    assert len(outer_f) == len(nxt), "Outer boundary has disconnected component"
    # Face adjacency graph within patch (for Cor. 2.3(6))
    face_sizes = [len(cyc) for cyc in faces]
    face_adj = [set() for _ in faces]
    for (a, b), fi in dir_e.items():
        if (b, a) in dir_e:
            fj = dir_e[(b, a)]
            face_adj[fi].add(fj)
    return {
        "P": P,
        "faces": faces,
        "edges": edges,
        "outer_v": outer_v,      # P[-1] -> ... -> P[0] (CCW, patch on left)
        "outer_f": outer_f,      # face index of edge (outer_v[i], outer_v[i+1])
        "face_sizes": face_sizes,
        "face_adj": face_adj,
    }


def has_dyadic_cycle(adj_edges, targets=POW):
    """Exact check for a simple cycle of length in `targets` via degree-2 path contraction."""
    max_t = max(targets)
    adj = defaultdict(list)
    for u, v, w in adj_edges:
        if u == v:
            if w in targets:
                return w
            continue
        adj[u].append((v, w))
        adj[v].append((u, w))

    # Contract degree-2 vertices into weighted multigraph on branch vertices (deg >= 3)
    branch = {v for v, nb in adj.items() if len(nb) != 2}
    if not branch:
        # Pure cycle component(s)
        visited = set()
        for start in adj:
            if start in visited:
                continue
            tot, cur, prev = 0, start, None
            while True:
                visited.add(cur)
                nxt = None
                for v, w in adj[cur]:
                    if v != prev:
                        nxt, ew = v, w
                        break
                tot += ew
                prev, cur = cur, nxt
                if cur == start:
                    break
            if tot in targets:
                return tot
        return None

    radj = defaultdict(list)
    seen_half = set()
    for u in branch:
        for idx, (v, w) in enumerate(adj[u]):
            if (u, v, idx) in seen_half:
                continue
            tot = w
            prev, cur = u, v
            while cur not in branch:
                nb = adj[cur]
                if nb[0][0] == prev:
                    nxt, ew = nb[1]
                else:
                    nxt, ew = nb[0]
                tot += ew
                prev, cur = cur, nxt
            # Mark reverse half-edge
            for ridx, (rv, rw) in enumerate(adj[cur]):
                if rv == prev and (cur, rv, ridx) not in seen_half:
                    seen_half.add((cur, rv, ridx))
                    break
            seen_half.add((u, v, idx))
            if u == cur:
                if tot in targets:
                    return tot
            else:
                eid = len(seen_half)
                radj[u].append((cur, tot, eid))
                radj[cur].append((u, tot, eid))

    nodes = sorted(radj.keys())
    idx_of = {v: i for i, v in enumerate(nodes)}
    # Check 2-edge parallel cycles first
    for u in nodes:
        by_v = defaultdict(list)
        for v, w, _ in radj[u]:
            if idx_of[v] > idx_of[u]:
                by_v[v].append(w)
        for v, ws in by_v.items():
            for a in range(len(ws)):
                for b in range(a + 1, len(ws)):
                    if ws[a] + ws[b] in targets:
                        return ws[a] + ws[b]

    # Simple cycle DFS (start at smallest index node, prune at > max_t)
    for si, start in enumerate(nodes):
        stack = [(start, 0, {start}, None)]
        while stack:
            cur, dist, vis, last_eid = stack.pop()
            for nxt, w, eid in radj[cur]:
                if eid == last_eid:
                    continue
                nd = dist + w
                if nd > max_t:
                    continue
                if nxt == start:
                    if nd in targets:
                        return nd
                    continue
                if idx_of[nxt] > si and nxt not in vis:
                    stack.append((nxt, nd, vis | {nxt}, eid))
    return None


def check_pair(pseudo_name, c2_name, k_list):
    """
    Enumerate all valid planar, cubic, Lemma-1.3 gluings of pseudocluster `pseudo_name`
    to `c2_name` (both orientations) for each k in `k_list`.
    Returns {k: {"r2_0": [...], "r2_pos": [...]}} of surviving (unblocked) gluings.
    """
    P1, F1, base_fi, g_fi = PSEUDOS[pseudo_name]
    p1 = parse_patch(P1, F1, reverse=False)
    g_size = len(F1[g_fi])
    base_verts = set().union(*(F1[fi] for fi in base_fi))

    # Free vertices of g along O(c1) reversed: start at s1 = P1[0] going toward base_verts
    # p1["outer_v"] goes P1[-1] -> ... -> P1[0]; reverse gives P1[0] -> ... -> P1[-1].
    rev_o1 = p1["outer_v"][::-1]
    g_free_v = []
    for v in rev_o1:
        if v in base_verts:
            break
        g_free_v.append(v)
    G = len(g_free_v) - 1  # number of free shareable edges of g; edge 0 touches s1 = P1[0]

    P2_raw, F2_raw = SF_PATCHES[c2_name]
    p2_variants = [parse_patch(P2_raw, F2_raw, reverse=False)]
    p2_rev = parse_patch(P2_raw, F2_raw, reverse=True)
    # Deduplicate symmetric clusters
    if tuple(len(F2_raw[fi]) for fi in p2_variants[0]["outer_f"]) != tuple(len(F2_raw[fi]) for fi in p2_rev["outer_f"]):
        p2_variants.append(p2_rev)

    survivors = {k: {"r2_0": [], "r2_pos": []} for k in k_list}

    for ori, p2 in enumerate(p2_variants):
        c2_v = p2["outer_v"]  # z_0 = t2 (= P2[-1]), ..., z_q = s2 (= P2[0])
        c2_f = p2["outer_f"]
        q = len(c2_f)         # edge q-1 touches s2 = P2[0], never shareable since r1 >= 1

        # Offset vertex IDs of c2 so c1 and c2 are initially disjoint
        off = max(max(cyc) for cyc in F1) + 10
        e1_list = list(p1["edges"])
        e2_list = [(u + off, v + off) for (u, v) in p2["edges"]]
        s1, t1 = P1[0], P1[-1]
        s2, t2 = p2["P"][0] + off, p2["P"][-1] + off

        # Pre-filter forbidden face adjacencies on c2 (Cor. 2.3(5,6))
        valid_j = []
        for j in range(q - 1):  # j < q - 1 since z_q = s2 cannot be glued
            fi = c2_f[j]
            fsz = p2["face_sizes"][fi]
            if g_size == 9 and fsz == 9:
                continue  # Cor. 2.3(5)
            if g_size == 10 and fsz == 3 and any(p2["face_sizes"][nb] == 9 for nb in p2["face_adj"][fi]):
                continue  # Cor. 2.3(6)
            valid_j.append(j)
        valid_j_set = set(valid_j)

        # Enumerate all monotone non-crossing matchings M = [(i_1, j_1), ..., (i_m, j_m)]
        # obeying: distinct faces c2_f[j_r], and (i_{r+1}==i_r+1) <=> (j_{r+1}==j_r+1).
        matchings = []

        def dfs(i_min, j_min, cur, used_faces, prev_i, prev_j):
            if cur:
                matchings.append(list(cur))
            for i in range(i_min, G):
                for j in range(j_min, q - 1):
                    if j not in valid_j_set:
                        continue
                    fi = c2_f[j]
                    if fi in used_faces:
                        continue
                    if prev_i is not None:
                        if (i == prev_i + 1) != (j == prev_j + 1):
                            continue
                    # Edge 0 on g iff edge 0 on c2 (both touch f at s1=t2)
                    if (i == 0) != (j == 0):
                        continue
                    cur.append((i, j))
                    used_faces.add(fi)
                    dfs(i + 1, j + 1, cur, used_faces, i, j)
                    used_faces.remove(fi)
                    cur.pop()

        dfs(0, 0, [], set(), None, None)

        base_p_len = (len(P1) - 1) + (len(p2["P"]) - 1)

        for M in matchings:
            is_r2_zero = (M[0] == (0, 0))

            # Build Union-Find on vertices of c1 U c2
            parent = {}
            def find(x):
                while parent.get(x, x) != x:
                    parent[x] = parent.get(parent[x], parent[x])
                    x = parent[x]
                return x
            def union(a, b):
                ra, rb = find(a), find(b)
                if ra != rb:
                    parent[rb] = ra

            glued_e1 = set()
            glued_e2 = set()
            for i, j in M:
                u1, v1 = g_free_v[i], g_free_v[i + 1]
                u2, v2 = c2_v[j] + off, c2_v[j + 1] + off
                union(u1, u2)
                union(v1, v2)
                glued_e1.add(_e(u1, v1))
                glued_e2.add(_e(u2, v2))

            # Assemble simple edge set of c1 U c2 and verify simplicity + cubicity
            edge_set = set()
            bad = False
            for u, v in e1_list:
                ru, rv = find(u), find(v)
                if ru == rv:
                    bad = True; break
                ek = _e(ru, rv)
                if ek in edge_set:
                    bad = True; break
                edge_set.add(ek)
            if bad:
                continue
            for u, v in e2_list:
                if _e(u, v) in glued_e2:
                    continue
                ru, rv = find(u), find(v)
                if ru == rv:
                    bad = True; break
                ek = _e(ru, rv)
                if ek in edge_set:
                    bad = True; break
                edge_set.add(ek)
            if bad:
                continue

            # Check vertex degrees in c1 U c2 (+1 for the exterior f-arc edges at t1, s2, and s1/t2 if r2>0)
            deg = defaultdict(int)
            for u, v in edge_set:
                deg[u] += 1
                deg[v] += 1
            deg[find(t1)] += 1  # arc A1 leaves t1
            deg[find(s2)] += 1  # arc A1 enters s2
            if not is_r2_zero:
                deg[find(t2)] += 1  # arc A2 leaves t2
                deg[find(s1)] += 1  # arc A2 enters s1
            if any(d > 3 for d in deg.values()):
                continue

            # Reject if c1 U c2 ALONE already contains a forbidden cycle (independent of k, r1, r2)
            base_w_edges = [(u, v, 1) for (u, v) in edge_set]
            if has_dyadic_cycle(base_w_edges) is not None:
                continue

            # Test each k and valid arc split (r1, r2)
            rs1, rt1 = find(s1), find(t1)
            rs2, rt2 = find(s2), find(t2)
            for k in k_list:
                rem = k - base_p_len
                if is_r2_zero:
                    r2_vals = [0] if rem >= 1 else []
                else:
                    r2_vals = list(range(1, rem))  # r1 = rem - r2 >= 1
                for r2 in r2_vals:
                    r1 = rem - r2
                    w_edges = list(base_w_edges)
                    # Add arc A1 of length r1 between rt1 and rs2 (check no parallel edge if r1 == 1)
                    if r1 == 1 and _e(rt1, rs2) in edge_set:
                        continue
                    w_edges.append((rt1, rs2, r1))
                    if r2 > 0:
                        if r2 == 1 and _e(rt2, rs1) in edge_set:
                            continue
                        w_edges.append((rt2, rs1, r2))
                    if has_dyadic_cycle(w_edges) is None:
                        tag = (ori, tuple(M), r1, r2)
                        survivors[k]["r2_0" if is_r2_zero else "r2_pos"].append(tag)
                        break  # one surviving (r1, r2) suffices to mark this matching alive for k
    return survivors


def check_pair_minus_e0(pseudo_name, c2_name, k, avoid_edge_in_c2=None, require_glued_edge_in_c2=None, allow_r2_0=True, forbid_r2_0_maximality=False, return_ends=False):
    """Exact planar gluing verifier in G - e0: forbids `avoid_edge_in_c2` (in raw c2 coords) from
    participating in any dyadic cycle. If `require_glued_edge_in_c2` is set, restricts to matchings
    that actually glue that edge of c2 to the g-face of `pseudo_name`.
    If `forbid_r2_0_maximality` is True, skips r2==0 gluings that violate structural Pi_f-maximality
    (independent of cycles/e0):
      - (3,9) meeting a 3-face of c2 adjacent to 5 or 6 -> (3,9,3,5)/(3,9,3,5^3)/(3,9,3,6) in S_all;
      - (9,3,5) meeting a 3-face of c2 adjacent to 5 -> (5,3,9,3,5)/(5,3,9,3,5^3) in S_all;
      - (3,9)/(9,3,5) meeting either end of (3,5^3) -> (9,3,5^3)/(9,5^3,3) in S_all.
    Returns (r2_0_count, r2_pos_count) by default, or (r2_0_count, r2_pos_count, ends_mask) if return_ends=True
    where ends_mask has bit 0 (1) if r2==0 glues to P2_raw[0] (left end) and bit 1 (2) if to P2_raw[-1] (right end)."""
    P1, F1, base_fi, g_fi = PSEUDOS[pseudo_name]
    p1 = parse_patch(P1, F1, reverse=False)
    g_size = len(F1[g_fi])
    if pseudo_name == "(3,9,3)":
        # Both ends of g9 on \partial f are flanked by 3-faces -> free edges are g9's outer edges only, r2 >= 1
        rev_v = p1["outer_v"][::-1]
        rev_f = p1["outer_f"][::-1]
        g_idx = [i for i, fi in enumerate(rev_f) if fi == g_fi]
        g_free_v = [rev_v[i] for i in g_idx] + [rev_v[g_idx[-1] + 1]]
        allow_r2_0 = False
    else:
        base_verts = set().union(*(F1[fi] for fi in base_fi))
        rev_o1 = p1["outer_v"][::-1]
        g_free_v = []
        for v in rev_o1:
            if v in base_verts:
                break
            g_free_v.append(v)
    G = len(g_free_v) - 1

    P2_raw, F2_raw = SF_PATCHES[c2_name]
    # Keep both orientations with their endpoint bit:
    # rev=False glues t2 = P2_raw[-1] (right end -> bit 1 = 2); rev=True glues t2 = P2_raw[0] (left end -> bit 0 = 1).
    p2_variants = [
        (2, parse_patch(P2_raw, F2_raw, reverse=False)),
        (1, parse_patch(P2_raw, F2_raw, reverse=True)),
    ]

    r2_0_surv, r2_pos_surv, ends_mask = 0, 0, 0
    for end_bit, p2 in p2_variants:
        c2_v, c2_f = p2["outer_v"], p2["outer_f"]
        q = len(c2_f)
        off = max(max(cyc) for cyc in F1) + 10
        e1_list = list(p1["edges"])
        e2_list = [(u + off, v + off) for (u, v) in p2["edges"]]
        s1, t1 = P1[0], P1[-1]
        s2, t2 = p2["P"][0] + off, p2["P"][-1] + off
        avoid_off = _e(avoid_edge_in_c2[0] + off, avoid_edge_in_c2[1] + off) if avoid_edge_in_c2 else None
        req_off = _e(require_glued_edge_in_c2[0] + off, require_glued_edge_in_c2[1] + off) if require_glued_edge_in_c2 else None

        valid_j = []
        for j in range(q - 1):
            fi = c2_f[j]
            fsz = p2["face_sizes"][fi]
            if g_size == 9 and fsz == 9:
                continue
            if g_size == 10 and fsz == 3 and any(p2["face_sizes"][nb] == 9 for nb in p2["face_adj"][fi]):
                continue
            valid_j.append(j)
        valid_j_set = set(valid_j)
        if req_off is not None and not any(_e(c2_v[j] + off, c2_v[j + 1] + off) == req_off for j in valid_j):
            continue

        matchings = []

        def dfs(i_min, j_min, cur, used_faces, prev_i, prev_j):
            if cur:
                matchings.append(list(cur))
            for i in range(i_min, G):
                for j in range(j_min, q - 1):
                    if j not in valid_j_set:
                        continue
                    fi = c2_f[j]
                    if fi in used_faces:
                        continue
                    if prev_i is not None and ((i == prev_i + 1) != (j == prev_j + 1)):
                        continue
                    if allow_r2_0:
                        if (i == 0) != (j == 0):
                            continue
                    else:
                        if j == 0:
                            continue
                    cur.append((i, j))
                    used_faces.add(fi)
                    dfs(i + 1, j + 1, cur, used_faces, i, j)
                    used_faces.remove(fi)
                    cur.pop()

        dfs(0, 0, [], set(), None, None)
        base_p_len = (len(P1) - 1) + (len(p2["P"]) - 1)

        for M in matchings:
            is_r2_zero = allow_r2_0 and (M[0] == (0, 0))
            if is_r2_zero and forbid_r2_0_maximality:
                if c2_name == "(3,5^3)" and pseudo_name in ("(3,9)", "(9,3,5)"):
                    continue
                fi0 = c2_f[0]
                if p2["face_sizes"][fi0] == 3:
                    nb_sz = {p2["face_sizes"][nb] for nb in p2["face_adj"][fi0]}
                    if pseudo_name == "(3,9)" and (5 in nb_sz or 6 in nb_sz):
                        continue
                    if pseudo_name == "(9,3,5)" and (5 in nb_sz):
                        continue
            if req_off is not None:
                glued_c2 = {_e(c2_v[j] + off, c2_v[j + 1] + off) for _, j in M}
                if req_off not in glued_c2:
                    continue

            parent = {}
            def find(x):
                while parent.get(x, x) != x:
                    parent[x] = parent.get(parent[x], parent[x])
                    x = parent[x]
                return x
            def union(a, b):
                ra, rb = find(a), find(b)
                if ra != rb:
                    parent[rb] = ra

            glued_e2 = set()
            for i, j in M:
                u1, v1 = g_free_v[i], g_free_v[i + 1]
                u2, v2 = c2_v[j] + off, c2_v[j + 1] + off
                union(u1, u2)
                union(v1, v2)
                glued_e2.add(_e(u2, v2))

            edge_set = set()
            bad = False
            for u, v in e1_list:
                ru, rv = find(u), find(v)
                if ru == rv or _e(ru, rv) in edge_set:
                    bad = True
                    break
                edge_set.add(_e(ru, rv))
            if bad:
                continue
            for u, v in e2_list:
                if _e(u, v) in glued_e2:
                    continue
                ru, rv = find(u), find(v)
                if ru == rv or _e(ru, rv) in edge_set:
                    bad = True
                    break
                edge_set.add(_e(ru, rv))
            if bad:
                continue

            deg = defaultdict(int)
            for u, v in edge_set:
                deg[u] += 1
                deg[v] += 1
            deg[find(t1)] += 1
            deg[find(s2)] += 1
            if not is_r2_zero:
                deg[find(t2)] += 1
                deg[find(s1)] += 1
            if any(d > 3 for d in deg.values()):
                continue

            avoid_mapped = _e(find(avoid_off[0]), find(avoid_off[1])) if avoid_off else None
            base_w_edges = [(u, v, 1) for (u, v) in edge_set if _e(u, v) != avoid_mapped]
            if has_dyadic_cycle(base_w_edges) is not None:
                continue

            rs1, rt1, rs2, rt2 = find(s1), find(t1), find(s2), find(t2)
            rem = k - base_p_len
            r2_vals = [0] if (is_r2_zero and rem >= 1) else (list(range(1, rem)) if not is_r2_zero else [])
            for r2 in r2_vals:
                r1 = rem - r2
                w_edges = list(base_w_edges)
                if r1 == 1 and _e(rt1, rs2) in edge_set:
                    continue
                w_edges.append((rt1, rs2, r1))
                if r2 > 0:
                    if r2 == 1 and _e(rt2, rs1) in edge_set:
                        continue
                    w_edges.append((rt2, rs1, r2))
                if has_dyadic_cycle(w_edges) is None:
                    if is_r2_zero:
                        r2_0_surv += 1
                        ends_mask |= end_bit
                    else:
                        r2_pos_surv += 1
                    break
    return (r2_0_surv, r2_pos_surv, ends_mask) if return_ends else (r2_0_surv, r2_pos_surv)


def main():
    import os, sys
    _tools = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools"))
    if _tools not in sys.path:
        sys.path.insert(0, _tools)
    from discord_progress import DiscordProgress

    ks = [17, 18]
    pseudos = ("(3,9)", "(3,10)", "(9,3,5)")
    total_pairs = len(pseudos) * len(ks) * len(SF_PATCHES)
    done_pairs = 0

    with DiscordProgress("check_pseudo_disjoint (k=17,18)", total=total_pairs, detail="Sanity checks...", unit="pairs") as dp:
        # 1. Sanity check against HK Lemma 3.14 (k=17, 18)
        print("=== Sanity Check: HK Lemma 3.14 (k=17, 18) ===")
        l314_pairs = [
            ("(3,9)", "(6,3,6)"),
            ("(3,9)", "(3,5,6,3)"),
            ("(3,9)", "(3,9,3,5^3)"),
            ("(3,9)", "(3,5^3)"),
            ("(3,10)", "(6,3,6)"),
        ]
        for p, c2 in l314_pairs:
            s = check_pair(p, c2, [17, 18])
            print(f"  {p:<7} vs {c2:<12}: k=17 (r2=0:{len(s[17]['r2_0'])}, r2>0:{len(s[17]['r2_pos'])}) | "
                  f"k=18 (r2=0:{len(s[18]['r2_0'])}, r2>0:{len(s[18]['r2_pos'])})")

        # 2. Full sweep for k in {17, 18}
        print("\n=== Full Disjointness Sweep: Pseudoclusters vs S_F (k=17, 18) ===")
        summary_parts = []
        for p in pseudos:
            print(f"\n--- Pseudocluster {p} ---")
            for k in ks:
                disj, c1_only, c2_live = [], [], []
                for c2 in SF_PATCHES:
                    s = check_pair(p, c2, [k])[k]
                    if not s["r2_0"] and not s["r2_pos"]:
                        disj.append(c2)
                    elif not s["r2_pos"]:
                        c1_only.append((c2, len(s["r2_0"]), s["r2_0"][0]))
                    else:
                        c2_live.append((c2, len(s["r2_0"]), len(s["r2_pos"]), s["r2_pos"][0]))
                    done_pairs += 1
                    dp.update(done_pairs, detail=f"{p} k={k} vs {c2} (disjoint={len(disj)})")
                print(f"  k={k}: DISJOINT={len(disj)}/{len(SF_PATCHES)}")
                if c1_only:
                    print(f"    Case 1 only (r2=0): {[(x[0], x[1]) for x in c1_only]}")
                if c2_live:
                    print(f"    Case 2 LIVE (r2>0): {[(x[0], x[1], x[2]) for x in c2_live]}")
                summary_parts.append(f"{p}@{k}:{len(disj)}/{len(SF_PATCHES)}")
        dp.finish(" | ".join(summary_parts), ok=True)


if __name__ == "__main__":
    main()
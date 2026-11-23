#!/usr/bin/env python3
"""
Extension for claude/hk_pair_ext.py covering:
  1. 5^3 ear clusters & underlined bridge clusters (6^_3_6, 6^_9_6, ...)
  2. (3)^4/3 -> (10, 3, 10) pseudocluster
  3. Attachments to the 5-face end of (3,5)^* pseudoclusters
"""
from collections import defaultdict

# Pseudocluster unit sequences along \partial f:
# ("f", k) = k-face on f; ("5^3", "L"|"R") = 5-face on f with 3-ear on L/R roof;
# ("br", upper_sz) = two 6-faces on f + bridge 3-face + upper face of size upper_sz.
PSEUDO_SPECS = {
    "(3)^3/2":   [("f", 3), ("f", 9)],
    "(3)^7/5":   [("f", 3), ("f", 10)],
    "(3)^4/3":   [("f", 10), ("f", 3), ("f", 10)],   # both outer ends are 10-faces
    "(3,5)^8/3": [("f", 9), ("f", 3), ("f", 5)],     # 9-end (L) and 5-end (R)
    "(3,5)^7/3": [("f", 10), ("f", 3), ("f", 5)],    # 10-end (L) and 5-end (R)
}

MISSING_ORDINARY_SPECS = {
    # 5^3 ear family
    "(3,5^3)":             [("f", 3), ("5^3", "R")],
    "(9,3,5^3)":           [("f", 9), ("f", 3), ("5^3", "R")],
    "(5,9,3,5^3)":         [("f", 5), ("f", 9), ("f", 3), ("5^3", "R")],
    "(5,3,9,3,5^3)":       [("f", 5), ("f", 3), ("f", 9), ("f", 3), ("5^3", "R")],
    "(5^3,3,9,3,5^3)":     [("5^3", "L"), ("f", 3), ("f", 9), ("f", 3), ("5^3", "R")],
    "(9,5^3,3)":           [("f", 9), ("5^3", "L"), ("f", 3)],
    "(3,9,5^3,3)":         [("f", 3), ("f", 9), ("5^3", "L"), ("f", 3)],
    "(5^3,3,9,5,9,3,5^3)": [("5^3", "L"), ("f", 3), ("f", 9), ("f", 5),
                            ("f", 9), ("f", 3), ("5^3", "R")],
    # Underlined bridge family
    "(6^_3_6)":            [("br", 6)],
    "(6^_3_6,5)":          [("br", 6), ("f", 5)],
    "(6^_3_6,5,3)":        [("br", 6), ("f", 5), ("f", 3)],
    "(6^_3_6,6,3)":        [("br", 6), ("f", 6), ("f", 3)],
    "(6^_9_6)":            [("br", 9)],
    # Conservative boundary-only fallback (upper-face layout not in notebook)
    "(6^656_6)":           [("f", 6), ("f", 6)],
    "(6^6_5^6_6)":         [("f", 6), ("f", 6)],
}


def rev_units(units):
    out = []
    for u in reversed(units):
        if u[0] == "5^3":
            out.append(("5^3", "R" if u[1] == "L" else "L"))
        else:
            out.append(u)
    return out


def build_patch_graph(units):
    """Builds primal graph + ordered boundary path P = [x_0, ..., x_m] on \partial f."""
    adj = defaultdict(set)
    vid = 0
    def new_v():
        nonlocal vid
        vid += 1
        return vid
    def add_cycle(vs):
        for i in range(len(vs)):
            a, b = vs[i], vs[(i + 1) % len(vs)]
            adj[a].add(b); adj[b].add(a)

    x_cur, y_cur = new_v(), new_v()
    P = [x_cur]

    for unit in units:
        kind = unit[0]
        if kind == "f":
            k = unit[1]
            x_next = new_v()
            P.append(x_next)
            if k == 3:
                add_cycle([x_cur, x_next, y_cur])
                x_cur = x_next
            else:
                y_next = new_v()
                roof = [new_v() for _ in range(k - 4)]
                add_cycle([x_cur, x_next, y_next] + list(reversed(roof)) + [y_cur])
                x_cur, y_cur = x_next, y_next

        elif kind == "5^3":
            side = unit[1]
            x_next, y_next, b, w = new_v(), new_v(), new_v(), new_v()
            P.append(x_next)
            add_cycle([x_cur, x_next, y_next, b, y_cur])
            if side == "R":
                add_cycle([b, y_next, w])
            else:
                add_cycle([y_cur, b, w])
            x_cur, y_cur = x_next, y_next

        elif kind == "br":
            u_sz = unit[1]
            x_mid, x_next = new_v(), new_v()
            y_mid, y_next = new_v(), new_v()
            u1, u2, p1, p2 = new_v(), new_v(), new_v(), new_v()
            qs = [new_v() for _ in range(u_sz - 4)]
            P.extend([x_mid, x_next])
            add_cycle([x_cur, x_mid, y_mid, u1, p1, y_cur])
            add_cycle([x_mid, x_next, y_next, p2, u2, y_mid])
            add_cycle([y_mid, u2, u1])
            add_cycle([u1, u2, p2] + qs + [p1])
            x_cur, y_cur = x_next, y_next

    return adj, P


def patch_omega(units):
    """Exact set of achievable cycle extensions omega >= 0 in the planar patch."""
    adj, P = build_patch_graph(units)
    P_set = set(P)
    # Remove boundary edges of P so detours stay strictly off P
    for i in range(len(P) - 1):
        adj[P[i]].discard(P[i + 1])
        adj[P[i + 1]].discard(P[i])

    # Contract non-P degree-2 vertices into weighted multigraph edges for fast DFS
    wadj = {v: [(u, 1) for u in nbrs] for v, nbrs in adj.items()}
    for v in list(wadj.keys()):
        if v not in P_set and len(wadj[v]) == 2:
            (a, w1), (b, w2) = wadj.pop(v)
            if a == b:
                continue
            wadj[a] = [e for e in wadj[a] if e[0] != v] + [(b, w1 + w2)]
            wadj[b] = [e for e in wadj[b] if e[0] != v] + [(a, w1 + w2)]

    P_idx = {v: i for i, v in enumerate(P)}
    omega = {0}

    for i, start in enumerate(P):
        stack = [(start, 0, {start})]
        while stack:
            u, dist, vis = stack.pop()
            for nxt, w in wadj.get(u, ()):
                if nxt in vis:
                    continue
                if nxt in P_idx:
                    j = P_idx[nxt]
                    if j > i:
                        ext = (dist + w) - (j - i)
                        if ext >= 0:
                            omega.add(ext)
                else:
                    stack.append((nxt, dist + w, vis | {nxt}))
    return frozenset(omega)


def build_missing_pair_types(cluster_data_by_name, extra_ordinary_specs=None):
    """
    Returns pair entries for:
      - all PSEUDO_SPECS x MISSING_ORDINARY_SPECS (both orientations & both ends)
      - (3)^4/3 and 5-face end of (3,5)^* x all standard ordinary chains
    Each returned dict has: name, P_len, charge, omega, M, pseudo, ordinary.
    """
    ord_specs = dict(MISSING_ORDINARY_SPECS)
    if extra_ordinary_specs:
        ord_specs.update(extra_ordinary_specs)

    pairs = []
    for pname, punits in PSEUDO_SPECS.items():
        if pname not in cluster_data_by_name:
            continue
        p_cd = cluster_data_by_name[pname]
        p_omega = patch_omega(punits)

        # Orientations of the pseudocluster (covers 9/10-end AND 5-face end of (3,5)^*)
        p_orients = [punits]
        rp = rev_units(punits)
        if rp != punits:
            p_orients.append(rp)

        for oname, ounits in ord_specs.items():
            if oname not in cluster_data_by_name:
                continue
            o_cd = cluster_data_by_name[oname]
            o_omega = frozenset(o_cd[5])   # Lemma 4.1 set from CLUSTER_DATA

            o_orients = [ounits]
            ro = rev_units(ounits)
            if ro != ounits:
                o_orients.append(ro)

            seen_omegas = set()
            for pu in p_orients:
                for ou in o_orients:
                    # Merged chain + individual achievable sets (safe direction)
                    om = patch_omega(pu + ou) | o_omega | p_omega
                    if om in seen_omegas:
                        continue
                    seen_omegas.add(om)
                    pairs.append({
                        "name":     f"{pname}+{oname}#{len(seen_omegas)}",
                        "P_len":    p_cd[1] + o_cd[1],
                        "charge":   p_cd[2] + o_cd[2],
                        "omega":    om,
                        "M":        max(om),
                        "pseudo":   pname,
                        "ordinary": oname,
                    })
    return pairs
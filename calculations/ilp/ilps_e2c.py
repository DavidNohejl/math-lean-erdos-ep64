#!/usr/bin/env python3
"""
ilps_e2c.py - HK Section 5 ILPs: standard vs. per-edge degraded (Hypothesis E) using all 36 §8.3 patches.

Usage:
    python ilps_e2c.py           # literal Lemma 4.1 M values (M=7,8 for (6^_3_6,5/6,3) at k>=19)
    python ilps_e2c.py --pseudo  # also apply PSEUDO_M for (3) and (3,5) partitions
"""
import sys
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

F = Fraction
USE_PSEUDO = "--pseudo" in sys.argv

def rng_excl(hi, excl=()):
    return frozenset(x for x in range(0, hi + 1) if x not in excl)

# name, |P|, in S_P, in S_F, M (k<=18), Omega (k<=18), ch_f (|f|>=11, Lemma 5.4)
CD = [
    ("(3)^3/2", 2, True, True, 1, rng_excl(1), F(3, 2)),
    ("(3)^7/5", 2, True, True, 1, rng_excl(1), F(7, 5)),
    ("(3)^4/3", 2, True, True, 1, rng_excl(1), F(4, 3)),
    ("(5)", 2, False, False, 3, frozenset({0, 3}), F(1)),
    ("(3,5)^8/3", 3, True, True, 3, rng_excl(3), F(8, 3)),
    ("(3,5)^7/3", 3, True, True, 3, rng_excl(3), F(7, 3)),
    ("(3,5,3)", 4, True, True, 3, rng_excl(3), F(8, 3)),
    ("(6,3,6)", 4, True, True, 4, rng_excl(4, (2,)), F(10, 3)),
    ("(6,3,6,5)", 5, True, True, 6, rng_excl(6, (2,)), F(4)),
    ("(3,6,6,3)", 5, True, True, 6, rng_excl(6), F(11, 3)),
    ("(3,5,6,3)", 5, True, True, 5, rng_excl(5, (2,)), F(4)),
    ("(6,3,6,6,3)", 6, True, True, 8, rng_excl(8, (5,)), F(5)),
    ("(6,3,6,5,3)", 6, True, True, 7, rng_excl(7, (2, 5)), F(16, 3)),
    ("(3,6)", 3, False, True, 4, rng_excl(4, (2,)), F(2)),
    ("(3,6,5)", 4, False, True, 5, rng_excl(5, (2,)), F(8, 3)),
    ("(9,3,5,3)", 5, True, True, 8, rng_excl(8, (5,)), F(11, 3)),
    ("(3,9,3,5,3)", 6, True, True, 8, rng_excl(8, (5,)), F(29, 6)),
    ("(3,9,3,5)", 5, True, True, 7, rng_excl(7, (2, 5)), F(25, 6)),
    ("(5,3,9,3,5)", 6, True, True, 7, rng_excl(7, (2, 5)), F(16, 3)),
    ("(3,6,6,3,6,6,3)", 8, True, True, 10, rng_excl(10), F(20, 3)),
    ("(3,6,5,6,3)", 6, True, True, 8, rng_excl(8, (5,)), F(13, 3)),
    ("(9,3,6)", 4, True, True, 7, rng_excl(7, (2, 5)), F(8, 3)),
    ("(3,9,3,6)", 5, True, True, 7, rng_excl(7, (2, 5)), F(23, 6)),
    ("(3,5^3)", 3, True, True, 4, rng_excl(4), F(8, 3)),
    ("(6^656_6)", 3, False, False, 0, frozenset({0}), F(7, 6)),
    ("(6^6_5^6_6)", 4, False, False, 0, frozenset({0}), F(2)),
    ("(6^_3_6)", 3, False, False, 6, frozenset({0, 6}), F(2)),
    ("(6^_3_6,5)", 4, False, False, 6, frozenset({0, 6}), F(8, 3)),
    ("(6^_3_6,5,3)", 5, True, True, 8, rng_excl(8, (5,)), F(4)),
    ("(6^_3_6,6,3)", 5, True, True, 9, rng_excl(9, (2,)), F(11, 3)),
    ("(6^_9_6)", 3, False, False, 6, frozenset({0, 6}), F(5, 3)),
    ("(9,3,5^3)", 4, True, True, 8, rng_excl(8, (5,)), F(19, 6)),
    ("(3,9,3,5^3)", 5, True, True, 8, rng_excl(8, (5,)), F(13, 3)),
    ("(5,9,3,5^3)", 5, True, True, 7, rng_excl(7, (2, 5)), F(23, 6)),
    ("(5,3,9,3,5^3)", 6, True, True, 8, rng_excl(8, (5,)), F(11, 2)),
    ("(5^3,3,9,3,5^3)", 6, True, True, 9, rng_excl(9, (2,)), F(17, 3)),
    ("(9,5^3,3)", 4, True, True, 8, rng_excl(8, (5,)), F(3)),
    ("(3,9,5^3,3)", 5, True, True, 9, rng_excl(9, (2,)), F(25, 6)),
    ("(5^3,3,9,5,9,3,5^3)", 8, True, True, 14, rng_excl(14), F(20, 3)),
]

DOWNGRADE_19 = {
    "(6^_3_6,5,3)": (7, rng_excl(7)),
    "(6^_3_6,6,3)": (8, rng_excl(8, (2,))),
}
PSEUDO_M = {"(3)^3/2": 7, "(3)^7/5": 8, "(3)^4/3": 11, "(3,5)^8/3": 7, "(3,5)^7/3": 8}

PSEUDO_PATCHES = {
    "(3)^3/2": ((0, 1, 2), [(1, 2, 3), (0, 1, 3, 4, 5, 6, 7, 8, 9)], ()),
    "(3)^7/5": ((0, 1, 2), [(1, 2, 3), (0, 1, 3, 4, 5, 6, 7, 8, 9, 10)], ()),
    "(3)^4/3": ((0, 1, 2, 3), [(1, 2, 4), (0, 1, 4, 5, 6, 7, 8, 9, 10, 11), (2, 3, 12, 13, 14, 15, 16, 17, 5, 4)], ()),
    "(3,5)^8/3": ((0, 1, 2, 3), [(1, 2, 4), (2, 3, 6, 5, 4), (0, 1, 4, 5, 7, 8, 9, 10, 11)], ()),
    "(3,5)^7/3": ((0, 1, 2, 3), [(1, 2, 4), (2, 3, 6, 5, 4), (0, 1, 4, 5, 7, 8, 9, 10, 11, 12)], ()),
}
# Subset of S_P \ {(6,3,6)} proved disjoint from both (3,6) and (3,6,5) for all k >= 9
# (Lemmas 3.4(3), 3.5(1), 3.6(1), 3.10, 3.11, 3.13(ii)).
DISJ_365 = (
    "(3)^3/2", "(3)^7/5", "(3)^4/3", "(3,5)^8/3", "(3,5)^7/3", "(3,5,3)",
    "(6,3,6,5)", "(6,3,6,5,3)", "(3,5^3)", "(6^_3_6,5,3)", "(6^_3_6,6,3)",
    "(9,3,5,3)", "(3,9,3,5,3)", "(3,9,3,5)", "(5,3,9,3,5)", "(9,3,6)", "(3,9,3,6)",
    "(9,3,5^3)", "(3,9,3,5^3)", "(5,9,3,5^3)", "(5,3,9,3,5^3)", "(5^3,3,9,3,5^3)",
    "(9,5^3,3)", "(3,9,5^3,3)", "(5^3,3,9,5,9,3,5^3)",
)
DISJ_365_SET = frozenset(DISJ_365)

# Section 8.3 face lists: base_type -> (P, [face_cycles], base_excluded_face_indices)
PATCHES = {
    # Figure 2 (S_S)
    "(3)": ((0, 2), [(0, 2, 1)], ()),
    "(3,5)": ((0, 1, 4), [(0, 1, 2), (1, 4, 5, 3, 2)], ()),
    "(5)": ((0, 3), [(0, 3, 4, 2, 1)], ()),
    "(3,5,3)": ((0, 1, 4, 6), [(0, 1, 2), (4, 6, 5), (1, 4, 5, 3, 2)], ()),
    "(6,3,6)": ((0, 3, 6, 8), [(3, 6, 4), (0, 3, 4, 5, 2, 1), (6, 8, 9, 7, 5, 4)], ()),
    "(6,3,6,5)": ((0, 3, 6, 8, 11), [(3, 6, 4), (8, 11, 12, 10, 9), (0, 3, 4, 5, 2, 1), (6, 8, 9, 7, 5, 4)], ()),
    "(3,6,6,3)": ((0, 1, 5, 9, 11), [(0, 1, 2), (9, 11, 10), (1, 5, 6, 4, 3, 2), (5, 9, 10, 8, 7, 6)], ()),
    "(3,5,6,3)": ((0, 1, 4, 8, 10), [(0, 1, 2), (8, 10, 9), (1, 4, 5, 3, 2), (4, 8, 9, 7, 6, 5)], ()),
    "(6,3,6,6,3)": ((0, 3, 6, 8, 12, 14), [(3, 6, 4), (12, 14, 13), (0, 3, 4, 5, 2, 1), (6, 8, 9, 7, 5, 4), (8, 12, 13, 11, 10, 9)], ()),
    "(6,3,6,5,3)": ((0, 3, 6, 8, 11, 13), [(3, 6, 4), (11, 13, 12), (8, 11, 12, 10, 9), (0, 3, 4, 5, 2, 1), (6, 8, 9, 7, 5, 4)], ()),
    "(3,6)": ((0, 1, 5), [(0, 1, 2), (1, 5, 6, 4, 3, 2)], ()),
    "(3,6,5)": ((0, 1, 5, 8), [(0, 1, 2), (5, 8, 9, 7, 6), (1, 5, 6, 4, 3, 2)], ()),
    "(9,3,5,3)": ((0, 5, 9, 10, 12), [(5, 9, 7), (10, 12, 11), (9, 10, 11, 8, 7), (0, 5, 7, 8, 6, 4, 3, 2, 1)], ()),
    "(3,9,3,5,3)": ((0, 1, 6, 10, 11, 13), [(0, 1, 2), (6, 10, 8), (11, 13, 12), (10, 11, 12, 9, 8), (1, 6, 8, 9, 7, 5, 4, 3, 2)], ()),
    "(3,9,3,5)": ((0, 1, 6, 10, 11), [(0, 1, 2), (6, 10, 8), (10, 11, 12, 9, 8), (1, 6, 8, 9, 7, 5, 4, 3, 2)], ()),
    "(5,3,9,3,5)": ((0, 2, 5, 9, 12, 13), [(2, 5, 3), (9, 12, 10), (0, 2, 3, 4, 1), (12, 13, 14, 11, 10), (5, 9, 10, 11, 8, 7, 6, 4, 3)], ()),
    "(3,6,6,3,6,6,3)": ((0, 1, 5, 8, 11, 13, 17, 19), [(0, 1, 2), (8, 11, 9), (17, 19, 18), (1, 5, 6, 4, 3, 2), (5, 8, 9, 10, 7, 6), (11, 13, 14, 12, 10, 9), (13, 17, 18, 16, 15, 14)], ()),
    "(3,6,5,6,3)": ((0, 1, 5, 8, 12, 14), [(0, 1, 2), (12, 14, 13), (5, 8, 9, 7, 6), (1, 5, 6, 4, 3, 2), (8, 12, 13, 11, 10, 9)], ()),
    "(9,3,6)": ((0, 5, 9, 11), [(5, 9, 7), (9, 11, 12, 10, 8, 7), (0, 5, 7, 8, 6, 4, 3, 2, 1)], ()),
    "(3,9,3,6)": ((0, 1, 6, 10, 12), [(0, 1, 2), (6, 10, 8), (10, 12, 13, 11, 9, 8), (1, 6, 8, 9, 7, 5, 4, 3, 2)], ()),
    # Figure 3 (S_C)
    "(3,5^3)": ((0, 2, 4), [(0, 2, 1), (3, 5, 6), (2, 4, 5, 3, 1)], ()),
    "(6^656_6)": ((0, 9, 15), [(5, 10, 12, 13, 6), (0, 9, 10, 5, 2, 1), (3, 2, 5, 6, 7, 4), (7, 6, 13, 14, 11, 8), (9, 15, 16, 17, 12, 10), (17, 18, 19, 14, 13, 12)], (0, 1, 2, 3, 4, 5)),
    "(6^6_5^6_6)": ((0, 5, 10, 15), [(5, 10, 11, 8, 6), (0, 5, 6, 3, 2, 1), (3, 6, 8, 9, 7, 4), (10, 15, 16, 17, 13, 11), (11, 13, 14, 12, 9, 8)], (0, 1, 2, 3, 4)),
    "(6^_3_6)": ((0, 5, 10), [(4, 6, 7), (0, 5, 6, 4, 2, 1), (2, 4, 7, 8, 9, 3), (5, 10, 11, 8, 7, 6)], (2,)),
    "(6^_3_6,5)": ((0, 5, 10, 12), [(4, 6, 7), (11, 10, 12, 13, 14), (0, 5, 6, 4, 2, 1), (2, 4, 7, 8, 9, 3), (5, 10, 11, 8, 7, 6)], (3,)),
    "(6^_3_6,5,3)": ((0, 5, 10, 12, 15), [(4, 6, 7), (12, 15, 13), (11, 10, 12, 13, 14), (0, 5, 6, 4, 2, 1), (2, 4, 7, 8, 9, 3), (5, 10, 11, 8, 7, 6)], ()),
    "(6^_3_6,6,3)": ((0, 5, 10, 13, 16), [(4, 6, 7), (13, 16, 14), (0, 5, 6, 4, 2, 1), (2, 4, 7, 8, 9, 3), (5, 10, 11, 8, 7, 6), (11, 10, 13, 14, 15, 12)], ()),
    "(6^_9_6)": ((0, 6, 13), [(5, 7, 9), (0, 6, 7, 5, 2, 1), (6, 13, 14, 11, 9, 7), (2, 5, 9, 11, 12, 10, 8, 4, 3)], (3,)),
    "(9,3,5^3)": ((0, 5, 7, 9), [(5, 7, 6), (8, 10, 11), (7, 9, 10, 8, 6), (0, 5, 6, 8, 11, 4, 3, 2, 1)], ()),
    "(3,9,3,5^3)": ((0, 1, 6, 8, 10), [(0, 1, 2), (6, 8, 7), (9, 11, 12), (8, 10, 11, 9, 7), (1, 6, 7, 9, 12, 5, 4, 3, 2)], ()),
    "(5,9,3,5^3)": ((0, 3, 8, 10, 12), [(8, 10, 9), (11, 13, 14), (0, 3, 4, 2, 1), (10, 12, 13, 11, 9), (3, 8, 9, 11, 14, 7, 6, 5, 4)], (2,)),
    "(5,3,9,3,5^3)": ((0, 2, 3, 8, 10, 12), [(2, 3, 4), (8, 10, 9), (11, 13, 14), (0, 2, 4, 5, 1), (10, 12, 13, 11, 9), (3, 8, 9, 11, 14, 7, 6, 5, 4)], ()),
    "(5^3,3,9,3,5^3)": ((0, 2, 3, 8, 10, 12), [(1, 5, 6), (2, 3, 4), (8, 10, 9), (11, 13, 14), (0, 2, 4, 5, 1), (10, 12, 13, 11, 9), (3, 8, 9, 11, 14, 7, 6, 5, 4)], ()),
    "(9,5^3,3)": ((0, 6, 10, 12), [(8, 7, 9), (10, 12, 11), (6, 10, 11, 9, 7), (0, 6, 7, 8, 5, 4, 3, 2, 1)], ()),
    "(3,9,5^3,3)": ((0, 1, 7, 11, 13), [(0, 1, 2), (9, 8, 10), (11, 13, 12), (7, 11, 12, 10, 8), (1, 7, 8, 9, 6, 5, 4, 3, 2)], ()),
    "(5^3,3,9,5,9,3,5^3)": ((0, 4, 6, 8, 13, 18, 20, 22), [(2, 1, 3), (4, 6, 5), (18, 20, 19), (21, 23, 24), (0, 4, 5, 3, 1), (8, 13, 14, 12, 9), (20, 22, 23, 21, 19), (6, 8, 9, 10, 11, 7, 2, 3, 5), (13, 18, 19, 21, 24, 17, 16, 15, 14)], ()),
}

def base_name(name):
    return name.split("^")[0] if name in ("(3)^3/2", "(3)^7/5", "(3)^4/3", "(3,5)^8/3", "(3,5)^7/3") else name

def _edge(u, v):
    return (u, v) if u < v else (v, u)

def _is_simple_path(edges, s, t):
    if not edges:
        return False
    adj = {}
    for u, v in edges:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    if s not in adj or t not in adj or len(adj[s]) != 1 or len(adj[t]) != 1:
        return False
    for v, nbrs in adj.items():
        if v != s and v != t and len(nbrs) != 2:
            return False
    seen = {s}
    cur = s
    while cur != t:
        nxt = [w for w in adj[cur] if w not in seen]
        if not nxt:
            return False
        cur = nxt[0]
        seen.add(cur)
    return len(seen) == len(adj)

def compute_degraded_variants(name, allow_upper_u=True):
    """Deduplicated Omega'(H - e) over all non-base edges e in E(H) \\ E(P(H))."""
    bn = base_name(name)
    P, faces, base_excl = PSEUDO_PATCHES[name] if (USE_PSEUDO and name in PSEUDO_PATCHES) else PATCHES[bn]
    excl = set(base_excl)
    if not allow_upper_u:
        if bn == "(6^_3_6,5,3)": excl.add(4)
        elif bn == "(6^_3_6,6,3)": excl.add(3)
    p_edges = frozenset(_edge(P[i], P[i + 1]) for i in range(len(P) - 1))
    f_edges = [frozenset(_edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))) for cyc in faces]
    all_nonbase = set().union(*f_edges) - p_edges
    usable = [i for i in range(len(faces)) if i not in excl]

    detours = []
    s, t = P[0], P[-1]
    base_len = len(P) - 1
    for mask in range(1 << len(usable)):
        Q = set(p_edges)
        for bit, fi in enumerate(usable):
            if (mask >> bit) & 1:
                Q ^= f_edges[fi]
        if _is_simple_path(Q, s, t):
            detours.append((frozenset(Q), len(Q) - base_len))

    seen = set()
    for e in all_nonbase:
        seen.add(frozenset(w for Q, w in detours if e not in Q))
    return sorted(seen, key=lambda om: (max(om), sorted(om)))

N = len(CD)
NAMES = [c[0] for c in CD]
IDX = {n: i for i, n in enumerate(NAMES)}
BETA = [IDX[n] for n in ("(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)")]
POW = {4, 8, 16, 32, 64, 128}
SF = [c[3] for c in CD]
SP = [c[2] for c in CD]

VARIANTS_LE18 = [compute_degraded_variants(n, allow_upper_u=True) for n in NAMES]
VARIANTS_GE19 = [compute_degraded_variants(n, allow_upper_u=False) for n in NAMES]

T14 = {"(3)^3/2", "(3)^7/5", "(3)^4/3", "(5)", "(3,6)", "(6,3,6)", "(3,6,5)", "(6,3,6,5)",
       "(6^_3_6,6,3)", "(6^_3_6)", "(6^_3_6,5)", "(6^656_6)", "(6^6_5^6_6)", "(6^_9_6)", "(9,3,6)"}
T14P = ["(3)^3/2", "(3)^7/5", "(3)^4/3", "(6,3,6)", "(6^_3_6,6,3)", "(6,3,6,5)"]
T15 = {"(5)", "(6^_3_6)", "(6^_3_6,5)", "(6^656_6)", "(6^6_5^6_6)", "(6^_9_6)"}

def alpha(k):
    v = 1
    while v <= k: v <<= 1
    return v

def lemma57(k):
    return max(2 * k / 3, 40 / 6 + 2 * (k - 8) / 3, 17 / 3 + 2 * (k - 6) / 3)

def row(d):
    r = np.zeros(N + 1)
    for n, c in d.items(): r[IDX[n]] = c
    return r

def M_and_omega(i, k):
    n = NAMES[i]
    m, om = CD[i][4], CD[i][5]
    if k >= 19 and n in DOWNGRADE_19:
        m, om = DOWNGRADE_19[n]
    if USE_PSEUDO and n in PSEUDO_M:
        m = PSEUDO_M[n]
    return m, om

def hits_om(om, k):
    return any((k + w) in POW for w in om)

def subcases():
    """HK sec.5 sub-cases for k in {17,18} (eqs 24-58)."""
    sf = [n for n in NAMES if CD[IDX[n]][3]]
    s3 = {"(3)^3/2": 1, "(3)^7/5": 1, "(3)^4/3": 1}
    H = ["(6,3,6,6,3)", "(6,3,6,5,3)", "(6^_3_6,5,3)", "(6^_3_6,6,3)", "(9,3,5,3)", "(3,9,3,5,3)",
         "(3,9,3,5)", "(5,3,9,3,5)", "(3,6,6,3,6,6,3)", "(3,6,5,6,3)", "(9,3,6)", "(3,9,3,6)",
         "(9,3,5^3)", "(3,9,3,5^3)", "(5,9,3,5^3)", "(5,3,9,3,5^3)", "(5^3,3,9,3,5^3)",
         "(9,5^3,3)", "(3,9,5^3,3)", "(5^3,3,9,5,9,3,5^3)"]
    C = []
    C.append([({"(3)^3/2": 1, "(3,5)^8/3": 1}, 0, 0), ({"(6,3,6)": 1}, 0, 1), ({"(3)^7/5": 1}, 0, 2)])
    C.append([({"(3)^3/2": 1, "(3,5)^8/3": 1}, 0, 0), ({"(6,3,6)": 1}, 0, 1), ({"(3)^7/5": 1}, 3, 4), ({n: 1 for n in H}, 0, 0)])
    C.append([({"(3)^3/2": 1, "(3,5)^8/3": 1}, 0, 0), ({"(6,3,6)": 1}, 2, None), ({"(3)^7/5": 1}, 0, 0)])
    C.append([({"(3)^3/2": 1}, 3, 4), ({n: 1 for n in sf if n != "(3)^3/2"}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 0, 0), ({"(3)^3/2": 1}, 1, 2), ({n: 1 for n in H}, 0, 0),
              ({"(3,5^3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 0, 0), ({"(3)^3/2": 1}, 1, 2), ({n: 1 for n in H}, 0, 0),
              ({"(6,3,6)": 1}, 1, 1), ({"(3,5^3)": 1, "(3,5,6,3)": 1}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 0, 0), ({"(3)^3/2": 1}, 1, 2), ({n: 1 for n in H}, 0, 0),
              ({"(3,5,6,3)": 1}, 1, 1), ({"(6,3,6)": 1, "(3,5^3)": 1}, 0, 0),
              ({"(3)^7/5": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 2)])
    C.append([({"(3,5)^8/3": 1}, 0, 0), ({"(3)^3/2": 1}, 1, 2), ({n: 1 for n in H}, 0, 0),
              ({"(3,5^3)": 1}, 1, 1), ({"(6,3,6)": 1, "(3,5,6,3)": 1}, 0, 0),
              ({"(3)^7/5": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 3)])
    C.append([({"(3,5)^8/3": 1}, 2, 2), ({n: 1 for n in sf if n != "(3,5)^8/3"}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 1, 1), ({"(3)^3/2": 1}, 1, 2),
              ({n: 1 for n in sf if n not in ("(3,5)^8/3", "(3)^3/2")}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 1, 1), ({"(3)^3/2": 1, "(3,5^3)": 1}, 0, 0), ({n: 1 for n in H}, 0, 0),
              ({"(6,3,6,6,3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 1),
              ({"(6,3,6,5)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1),
              ({"(6,3,6,5,3)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1)])
    C.append([({"(3,5)^8/3": 1}, 1, 1), ({"(3)^3/2": 1}, 0, 0), ({n: 1 for n in H}, 0, 0),
              ({"(3,5^3)": 1}, 1, 1), ({"(6,3,6,6,3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 0),
              ({"(6,3,6,5)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1),
              ({"(6,3,6,5,3)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1), (s3, 0, 3)])
    return C

def k19_branches(e, om_e):
    """Exact 3-way split on non-exempt (3,6,5)/(3,6) vs DISJ_365 at k=19,
    intersected with the exact (3)^7/5 single-shift bound (Lemma 3.14(2) + cubicity):
    if a non-exempt (3)^7/5 is present (Omega={0,1,7,8}, w1=8), its disjoint non-exempt
    subset {(6,3,6) [M=4], (3)^3/2 [M=1]} satisfies 4*x[(6,3,6)] + x[(3)^3/2] <= 4
    (for |C_rem|<=1 trivially, and for |C_rem|>=2 by Lemma 4.2 since 19+8+[0,5] hits 32)."""
    d_cnt = {m: 1 for m in DISJ_365}
    d_m = {m: M_and_omega(IDX[m], 19)[0] for m in DISJ_365}
    e_in_d = (e is not None and NAMES[e] in DISJ_365_SET)
    w_d = max((w for w in om_e if w <= 13), default=0) if e_in_d else 0

    base_branches = [
        [({"(3,6,5)": 1}, 0, 0), ({"(3,6)": 1}, 0, 0)],
    ]
    for cname, cm, om_c, extra in (
        ("(3,6,5)", 5, rng_excl(5, (2,)), []),
        ("(3,6)", 4, rng_excl(4, (2,)), [({"(3,6,5)": 1}, 0, 0)]),
    ):
        base = extra + [({cname: 1}, 1, None)]
        # Sub-branch a: 0 non-exempt DISJ_365 clusters (check single-pair hit with exempt DISJ_365)
        if not (e_in_d and any((19 + w0 + we) in POW for w0 in om_c for we in om_e)):
            base_branches.append(base + [(d_cnt, 0, 0)])
        # Sub-branch b: >= 1 non-exempt DISJ_365 cluster -> Lemma 4.2 full interval [0, cm + sum(M_d)]
        cap_d = 12 - cm - w_d
        if cap_d >= 1:
            base_branches.append(base + [(d_cnt, 1, None), (d_m, None, cap_d)])

    branches = []
    for sc in base_branches:
        branches.append(sc + [({"(3)^7/5": 1}, 0, 0)])
        branches.append(sc + [({"(3)^7/5": 1}, 1, None), ({"(6,3,6)": 4, "(3)^3/2": 1}, None, 4)])
    return branches

def fmt_sol(x):
    d = {NAMES[i]: int(round(x[i])) for i in range(N) if round(x[i]) > 0}
    if round(x[N]) > 0: d["Vs"] = int(round(x[N]))
    return d

def solve(k, sc=None, e=None, om_e=None):
    """max total(f) with optional exempt cluster e having degraded extension set om_e."""
    n = N + 1
    c = np.zeros(n)
    for i, cd in enumerate(CD): c[i] = -float(cd[6])
    c[N] = -1 / 3
    ub = np.full(n, np.inf); lb = np.zeros(n)

    M_list, om_list = zip(*(M_and_omega(i, k) for i in range(N)))
    if k == 14:
        allowed = lambda i: NAMES[i] in T14
    elif k == 15:
        allowed = lambda i: NAMES[i] in T15
    else:
        allowed = lambda i: not hits_om(om_list[i], k)
    for i in range(N):
        if not allowed(i): ub[i] = 0

    if e is not None:
        if hits_om(om_e, k):
            return -np.inf, None
        if ub[e] == 0:
            # At k=14 (resp. 15), allowed(e) is False iff 2 (resp. 1) is in the exact patch usable_w(e),
            # even when HK's Lemma 4.1 lower bound om_list[e] omits 2; at k>=17, ub[e]==0 iff hits_om(om_list[e], k).
            # Whenever the degraded variant om_e avoids POW, e is allowed once (ub[e] = 1).
            ub[e] = 1
        lb[e] = 1

    shift = lambda d: d.get(NAMES[e], 0) if e is not None else 0
    rows, lo, hi = [], [], []
    rows.append(np.array([float(cd[1]) for cd in CD] + [1.0])); lo.append(k); hi.append(k)   # (13)
    if k == 14:
        rows.append(row({m: 1 for m in T14P})); lo.append(-np.inf); hi.append(1 + shift({m: 1 for m in T14P}))
        rows.append(np.array([1.0 if SF[i] else 0.0 for i in range(N)] + [0.0]))
        lo.append(-np.inf); hi.append(1.0 + (1.0 if (e is not None and SF[e]) else 0.0))
    if k in (19, 20):
        d23 = {"(3,5)^8/3": 1}
        rows.append(row(d23)); lo.append(-np.inf); hi.append(1 + shift(d23))
    if k == 19:
        d9 = {"(3)^3/2": 1, "(3,5)^8/3": 2}
        rows.append(row(d9)); lo.append(-np.inf); hi.append(2 + shift(d9))
    useF = k in (17, 18)
    if sc is not None:
        for d, l, u in sc:
            sh = shift(d)
            rows.append(row(d)); lo.append(-np.inf if l is None else l + sh); hi.append(np.inf if u is None else u + sh)

    integ = np.ones(n, dtype=int)
    bt = np.zeros(n)
    for i in BETA: bt[i] = 1.0
    eb = 1 if (e is not None and e in BETA) else 0
    max_sb_r1 = min(k // 3, max(2, (32 - k) // 6)) if k <= 31 else (alpha(k) - k) // 6

    def solve_with_beta_filter(extra_r, extra_l, extra_h, active_mask, allow_636_pair):
        res_best, res_sol = -np.inf, None
        ea_local = 1 if (e is not None and active_mask[e]) else 0
        for sb in range(max_sb_r1 + 1):
            bvals = {6 * j for j in range(sb + 1)}
            if eb and 6 in om_e:
                bvals |= {b + 6 for b in bvals}
            if ea_local and any((k + w0 + b) in POW for w0 in om_e for b in bvals):
                continue
            ub_f = ub.copy()
            for i in range(N):
                if not active_mask[i]:
                    continue
                if e is not None and i == e and ub_f[i] <= 1:
                    continue
                same_636 = (e is not None and not allow_636_pair and NAMES[e] == "(6,3,6)" and NAMES[i] == "(6,3,6)")
                if not ea_local:
                    om0 = frozenset({0})
                elif same_636:
                    om0 = om_e & frozenset({0, 1})  # 3-faces of two (6,3,6) are always disjoint
                else:
                    om0 = om_e
                if any((k + w0 + w1 + b) in POW for w0 in om0 for w1 in om_list[i] for b in bvals):
                    ub_f[i] = min(ub_f[i], 1.0 if (e is not None and i == e) else 0.0)
            sb_hi = np.inf if sb == max_sb_r1 else sb + eb
            R = rows + extra_r + [bt]
            L = lo + extra_l + [sb + eb]
            H = hi + extra_h + [sb_hi]
            r = milp(c, integrality=integ, constraints=LinearConstraint(np.array(R), L, H), bounds=Bounds(lb, ub_f))
            if r.success and -r.fun > res_best:
                res_best, res_sol = -r.fun, fmt_sol(r.x)
        return res_best, res_sol

    if k in (14, 15):
        return solve_with_beta_filter([], [], [], SP, allow_636_pair=False)

    act = SF if useF else SP
    cnt = np.array([1.0 if act[i] else 0.0 for i in range(N)] + [0.0])
    ea = 1 if (e is not None and act[e]) else 0
    Mv = np.array([
        float(M_list[i]) if act[i] else (1.0 if (not useF and SF[i]) else 0.0)
        for i in range(N)
    ] + [0.0])
    Me = Mv[e] if e is not None else 0.0

    best, best_sol = -np.inf, None
    if e is None:
        best = lemma57(k)
    else:
        v1, s1 = solve_with_beta_filter([cnt], [-np.inf], [1.0 + ea], act, allow_636_pair=useF)
        if v1 > best:
            best, best_sol = v1, s1
        if lemma57(k) > best:
            best, best_sol = lemma57(k), {"lemma57": True}

    # Regime II: >= 2 non-exempt active clusters, exact split on non-exempt beta count sb in [0, cap]
    gap = alpha(k) - k
    cap = gap // 6
    for sb in range(cap + 1):
        rem = gap - 6 * sb
        if e is None:
            w_eff = 0
        elif ea:
            w_eff = max((w for w in om_e if w <= rem), default=0)
        elif not useF and SF[e]:
            w_eff = 1 if (1 in om_e and 1 <= rem) else 0
        elif eb:
            w_eff = 6 if (6 in om_e and 6 <= rem) else 0
        else:
            w_eff = 0
        rhs_M = rem - 1 - w_eff
        if rhs_M < 0:
            continue
        sb_hi = np.inf if sb == cap else sb + eb
        R = rows + [cnt, Mv, bt]
        L = lo + [2.0 + ea, -np.inf, sb + eb]
        H = hi + [np.inf, rhs_M + Me, sb_hi]
        r = milp(c, integrality=integ, constraints=LinearConstraint(np.array(R), L, H), bounds=Bounds(lb, ub))
        if r.success and -r.fun > best:
            best, best_sol = -r.fun, fmt_sol(r.x)
    return best, best_sol

def solve_k(k, mode):
    vtable = VARIANTS_LE18 if k <= 18 else VARIANTS_GE19
    best, who, best_sol = -np.inf, "none", None

    def run_case(e, om_e, label):
        nonlocal best, who, best_sol
        if k in (17, 18) and mode != "exempt_nosc":
            scs = subcases()
        elif k == 19:
            scs = k19_branches(e, om_e)
        else:
            scs = [None]
        for sc in scs:
            v, sol = solve(k, sc, e, om_e)
            if v > best + 1e-9:
                best, who, best_sol = v, label, sol

    run_case(None, None, "none")
    if mode != "std":
        for e in range(N):
            for j, om_e in enumerate(vtable[e]):
                run_case(e, om_e, f"{NAMES[e]}*{j}(M'={max(om_e)})")
    return best, who, best_sol

if __name__ == "__main__":
    import os
    _tools = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools"))
    if _tools not in sys.path:
        sys.path.insert(0, _tools)
    from discord_progress import DiscordProgress

    nvar = sum(len(v) for v in VARIANTS_GE19)
    print(f"Loaded 36 §8.3 patches ({nvar} degraded variants across {N} cluster entries; pseudo={USE_PSEUDO})")
    print(f"{'k':>3} {'k-4':>4} | {'std':>7} {'ch*':>6} | {'exempt':>7} {'ch*':>6} {'worst e0 variant':<28} | witness (if POS)")
    ks = [k for k in range(14, 72) if k not in POW]
    allok_std, allok_ex = True, True
    with DiscordProgress(f"ilps_e2c (pseudo={USE_PSEUDO})", total=len(ks), detail="k=14..71", unit="k-values") as dp:
        for idx, k in enumerate(ks, 1):
            s, _, ssol = solve_k(k, "std")
            x, w, xsol = solve_k(k, "exempt")
            ok_s = (4 - k + s <= 1e-6)
            ok_x = (4 - k + x <= 1e-6)
            allok_std &= ok_s
            allok_ex &= ok_x
            if k <= 24 or not ok_s or not ok_x or k in (33, 34, 35):
                wit = ""
                if not ok_s: wit += f"STD={ssol} "
                if not ok_x: wit += f"EX={xsol}"
                print(f"{k:3d} {k-4:4d} | {s:7.3f} {4-k+s:+6.2f} | {x:7.3f} {4-k+x:+6.2f} {w:<28} | {wit}", flush=True)
            dp.update(idx, detail=f"k={k} | std={4-k+s:+.2f} | exempt={4-k+x:+.2f} ({w})")
        dp.finish(f"std all ch*<=0: {allok_std} | exempt all ch*<=0: {allok_ex}", ok=(allok_std and allok_ex))
    print(f"std all ch*<=0: {allok_std} | exempt all ch*<=0: {allok_ex}")
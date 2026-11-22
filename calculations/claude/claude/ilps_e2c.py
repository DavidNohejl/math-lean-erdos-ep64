#!/usr/bin/env python3
"""
ilps_e2.py - HK Section 5 ILPs, standard vs. edge-exempt (Hypothesis E) variant.

Exempt model: at most ONE cluster c0 of f contains e0. Its cycles through e0 do not count, so its
degraded extension set Omega' is unknown here; we take the most permissive choice Omega' = {0}
(contributes nothing to the dyadic budget, is not subject to the Omega-hit prohibition). Since a smaller
Omega' only enlarges the feasible set, the resulting maximum is a valid UPPER bound for any true Omega'.
All other clusters are unchanged (no cap of 1, no M-1 hack, no extra cutting planes).

CAVEATS not modelled (cycle-based facts of HK that might use e0): charges ch_f(c) (Lemma 5.4), disjointness
(Lemma 3.4), the k=14 T' bound, eq (23), and the 17/18 sub-case constraints. For the last three, the bound is
applied to the NON-exempt clusters only. Charges and disjointness are taken as in HK.
"""
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

F = Fraction
def rng_excl(hi, excl=()):
    return frozenset(x for x in range(0, hi + 1) if x not in excl)

# name, |P|, in S_P, in S_F, M, Omega (Lemma 4.1), ch_f (|f|>=11, Lemma 5.4)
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
N = len(CD)
NAMES = [c[0] for c in CD]
IDX = {n: i for i, n in enumerate(NAMES)}
BETA = [IDX[n] for n in ("(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)")]
POW = {4, 8, 16, 32, 64, 128}
SF = [c[3] for c in CD]
SP = [c[2] for c in CD]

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

def hits(i, k):
    return any((k + om) in POW for om in CD[i][5])

def subcases():
    """HK sec.5 sub-cases for k in {17,18} (eqs 24-58), paper-literal. (coeff dict, lo, hi)."""
    sf = [n for n in NAMES if CD[IDX[n]][3]]
    s3 = {"(3)^3/2": 1, "(3)^7/5": 1, "(3)^4/3": 1}
    z212 = ["(6,3,6,6,3)","(6,3,6,5,3)","(6^_3_6,5,3)","(6^_3_6,6,3)","(9,3,5,3)","(3,9,3,5,3)","(3,9,3,5)","(5,3,9,3,5)","(3,6,6,3,6,6,3)","(3,6,5,6,3)","(9,3,6)","(3,9,3,6)","(9,3,5^3)","(3,9,3,5^3)","(5,9,3,5^3)","(5,3,9,3,5^3)","(5^3,3,9,3,5^3)","(9,5^3,3)","(3,9,5^3,3)","(5^3,3,9,5,9,3,5^3)"]
    C = []
    H = ["(6,3,6,6,3)","(6,3,6,5,3)","(6^_3_6,5,3)","(6^_3_6,6,3)","(9,3,5,3)","(3,9,3,5,3)","(3,9,3,5)","(5,3,9,3,5)",
         "(3,6,6,3,6,6,3)","(3,6,5,6,3)","(9,3,6)","(3,9,3,6)","(9,3,5^3)","(3,9,3,5^3)","(5,9,3,5^3)","(5,3,9,3,5^3)",
         "(5^3,3,9,3,5^3)","(9,5^3,3)","(3,9,5^3,3)","(5^3,3,9,5,9,3,5^3)"]
    C.append([({"(3)^3/2": 1, "(3,5)^8/3": 1}, 0, 0), ({"(6,3,6)": 1}, 0, 1), ({"(3)^7/5": 1}, 0, 2)])
    C.append([({"(3)^3/2": 1, "(3,5)^8/3": 1}, 0, 0), ({"(6,3,6)": 1}, 0, 1), ({"(3)^7/5": 1}, 3, 4),
              ({n: 1 for n in H}, 0, 0)])
    C.append([({"(3)^3/2": 1, "(3,5)^8/3": 1}, 0, 0), ({"(6,3,6)": 1}, 2, None), ({"(3)^7/5": 1}, 0, 0)])
    C.append([({"(3)^3/2": 1}, 3, 4), ({n: 1 for n in sf if n != "(3)^3/2"}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 0, 0), ({"(3)^3/2": 1}, 1, 2), ({n: 1 for n in z212}, 0, 0),
              ({"(3,5^3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 0, 0), ({"(3)^3/2": 1}, 1, 2), ({n: 1 for n in z212}, 0, 0),
              ({"(6,3,6)": 1}, 1, 1), ({"(3,5^3)": 1, "(3,5,6,3)": 1}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 0, 0), ({"(3)^3/2": 1}, 1, 2), ({n: 1 for n in z212}, 0, 0),
              ({"(3,5,6,3)": 1}, 1, 1), ({"(6,3,6)": 1, "(3,5^3)": 1}, 0, 0),
              ({"(3)^7/5": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 2)])
    C.append([({"(3,5)^8/3": 1}, 0, 0), ({"(3)^3/2": 1}, 1, 2), ({n: 1 for n in z212}, 0, 0),
              ({"(3,5^3)": 1}, 1, 1), ({"(6,3,6)": 1, "(3,5,6,3)": 1}, 0, 0),
              ({"(3)^7/5": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 3)])
    C.append([({"(3,5)^8/3": 1}, 2, 2), ({n: 1 for n in sf if n != "(3,5)^8/3"}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 1, 1), ({"(3)^3/2": 1}, 1, 2),
              ({n: 1 for n in sf if n not in ("(3,5)^8/3", "(3)^3/2")}, 0, 0)])
    C.append([({"(3,5)^8/3": 1}, 1, 1), ({"(3)^3/2": 1, "(3,5^3)": 1}, 0, 0), ({n: 1 for n in z212}, 0, 0),
              ({"(6,3,6,6,3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 1),
              ({"(6,3,6,5)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1),
              ({"(6,3,6,5,3)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1)])
    C.append([({"(3,5)^8/3": 1}, 1, 1), ({"(3)^3/2": 1}, 0, 0), ({n: 1 for n in z212}, 0, 0),
              ({"(3,5^3)": 1}, 1, 1), ({"(6,3,6,6,3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 0),
              ({"(6,3,6,5)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1),
              ({"(6,3,6,5,3)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1), (s3, 0, 3)])
    return C


def solve(k, sc=None, e=None):
    """max total(f). e = index of the exempt cluster type (or None). sc = list of sub-case rows or None.
    Returns -inf if infeasible / exempt type not admissible."""
    n = N + 1
    c = np.zeros(n)
    for i, cd in enumerate(CD): c[i] = -float(cd[6])
    c[N] = -1 / 3
    ub = np.full(n, np.inf); lb = np.zeros(n)

    if k == 14:
        allowed = lambda i: NAMES[i] in T14
    elif k == 15:
        allowed = lambda i: NAMES[i] in T15
    else:
        allowed = lambda i: not hits(i, k)
    for i in range(N):
        if not allowed(i): ub[i] = 0
    if e is not None:
        if ub[e] == 0:
            # type was excluded; the exempt copy is admissible only if the exclusion came from Omega hitting a target
            if not hits(e, k): return -np.inf
            ub[e] = 1               # only the exempt copy may exist (other copies hit the target)
        lb[e] = 1

    ind = lambda names: 1 if (e is not None and NAMES[e] in names) else 0
    rows, lo, hi = [], [], []
    rows.append(np.array([float(cd[1]) for cd in CD] + [1.0])); lo.append(k); hi.append(k)   # (13)
    if k == 14:
        rows.append(row({m: 1 for m in T14P})); lo.append(-np.inf); hi.append(1 + ind(T14P))
    if k == 19:
        rows.append(row({"(3,5)^8/3": 1})); lo.append(-np.inf); hi.append(1 + ind(["(3,5)^8/3"]))   # (23)
    useF = k in (17, 18)
    if sc is not None:
        for d, l, u in sc:
            sh = ind(d)          # bounds apply to the non-exempt count
            rows.append(row(d)); lo.append(-np.inf if l is None else l + sh); hi.append(np.inf if u is None else u + sh)

    integ = np.ones(n, dtype=int)
    if k in (14, 15):
        r = milp(c, integrality=integ, constraints=LinearConstraint(np.array(rows), lo, hi), bounds=Bounds(lb, ub))
        return -r.fun if r.success else -np.inf

    act = SF if useF else SP
    cnt = np.array([1.0 if act[i] else 0.0 for i in range(N)] + [0.0])
    ea = 1 if (e is not None and act[e]) else 0                 # exempt cluster is active
    eb = 1 if (e is not None and e in BETA) else 0
    Mv = np.array([float(CD[i][4]) if act[i] else 0.0 for i in range(N)] + [0.0])
    Me = Mv[e] if e is not None else 0.0
    bt = np.zeros(n)
    for i in BETA: bt[i] = 1.0
    best = -np.inf

    if e is None:
        best = lemma57(k)                                        # regime I (HK 5.7)
    else:
        # regime I': at most one NON-exempt active cluster; no dyadic budget needed beyond single-cluster Omega
        r = milp(c, integrality=integ,
                 constraints=LinearConstraint(np.array(rows + [cnt]), lo + [-np.inf], hi + [1.0 + ea]),
                 bounds=Bounds(lb, ub))
        if r.success: best = max(best, -r.fun)
        best = max(best, lemma57(k))

    # regime II: >= 2 non-exempt active clusters, budget alpha-k-1 (Cor 4.5), beta = min(sum, cap)
    budget = alpha(k) - k - 1; cap = (alpha(k) - k) // 6
    base_r, base_l, base_h = rows + [cnt], lo + [2.0 + ea], hi + [np.inf]
    # variant A: S_b <= cap, M.x + 6 S_b <= budget ; variant B: S_b >= cap, M.x <= budget - 6 cap  (S_b = bt.x - eb)
    variants = [
        (rows + [cnt, Mv + 6 * bt, bt], lo + [2.0 + ea, -np.inf, -np.inf], hi + [np.inf, budget + Me * ea + 6 * eb, cap + eb]),
        (rows + [cnt, Mv, bt], lo + [2.0 + ea, -np.inf, cap + eb], hi + [np.inf, budget - 6 * cap + Me * ea, np.inf]),
    ]
    for R, L, H in variants:
        r = milp(c, integrality=integ, constraints=LinearConstraint(np.array(R), L, H), bounds=Bounds(lb, ub))
        if r.success: best = max(best, -r.fun)
    return best


def solve_k(k, mode):
    """mode: 'std' | 'exempt' (with HK sub-cases for 17/18) | 'exempt_nosc' (no sub-cases for 17/18)."""
    scs = subcases() if k in (17, 18) else [None]
    use_sc = (mode != "exempt_nosc")
    if k in (17, 18) and not use_sc: scs = [None]
    best, who = -np.inf, None
    for sc in scs:
        v = solve(k, sc, None)
        if v > best: best, who = v, "none"
        if mode != "std":
            for e in range(N):
                v = solve(k, sc, e)
                if v > best + 1e-9: best, who = v, NAMES[e]
    return best, who


if __name__ == "__main__":
    print(f"{'k':>3} {'k-4':>4} | {'std':>7} {'ch*':>6} | {'exempt':>7} {'ch*':>6} {'worst e0 cluster':<22}| {'exempt-noSC':>11} {'ch*':>6}")
    allok_std = True
    for k in range(14, 72):
        if k in POW: continue
        s, _ = solve_k(k, "std")
        x, w = solve_k(k, "exempt")
        nx = ""
        if k in (17, 18):
            y, wy = solve_k(k, "exempt_nosc"); nx = f"{y:11.3f} {4 - k + y:+6.2f} ({wy})"
        allok_std &= (4 - k + s <= 1e-6)
        flag = "" if 4 - k + x <= 1e-6 else "  <-- POS"
        print(f"{k:3d} {k-4:4d} | {s:7.3f} {4-k+s:+6.2f} | {x:7.3f} {4-k+x:+6.2f} {str(w):<22}| {nx}{flag}", flush=True)
    print("standard HK reproduced (all ch*<=0):", allok_std)
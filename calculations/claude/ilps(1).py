#!/usr/bin/env python3
"""
Heckman-Krakovski (2013) Section 5 integer programs, reproduced.
 
For a face f with |f| = k we maximise
    total(f) = sum_c ch_f(c) + |V_s|/3
over the cluster multiplicities S_X (and |V_s|), and require total(f) <= k - 4,
i.e. ch*(f) = (4 - k) + total(f) <= 0.
 
Constraints
  (13)  |f| = |V_s| + sum_X |S_X| * |P(X)|
  (17)  / (18)  no 2^m-cycle: sum_X |S_X| M_X + 6*beta <= alpha(k) - k - 1
        [Cor. 4.5; (17) sums over S_P for 19 <= k <= 71, (18) over S_F for k in {17,18}],
        only when |Pi_f(S_P or S_F)| >= 2 (otherwise Lemma 5.7 gives the bound).
  beta = beta(k, |S_(6^3 6)|, |S_(6^3 6,5)|, |S_(6^9 6)|)
       = min( sum of those three counts , floor((alpha(k) - k) / 6) )   [definition before Cor. 4.5]
  k = 17, 18: additionally the case analysis of the paper (see lit.py).
  k = 14, 15, 19: the extra constraints of Lemma 5.6 / Eq. (23).
 
Usage:  python ilps.py [paper|sole3|pseudo]            # table for k = 14..71
        python lit.py [paper|sole3]                    # per-sub-case breakdown for k = 17, 18 with witnesses
        
paper, sole3 are documented in lit.py.
 
pseudo = paper-literal sub-cases + the exact-sumset dyadic test of hk_exact.py (see its docstring):
         a 3-face next to a free 9/10-face ("pseudo cluster") has extension set {0,1,6,7}-like with GAPS,
         which the linear M-budget row cannot express, so for k <= EXACT_MAX_K the bound is
         min(paper MILP bound, exact-sumset bound).  Both are valid upper bounds, so the min is too.
         Depends on one unproven disjointness assumption (pseudo vs ordinary clusters), see hk_exact.py.
"""
 
from fractions import Fraction
import sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
 
TOL = 1e-6
 
 
def rng_excl(hi, excl=()):
    return frozenset(x for x in range(0, hi + 1) if x not in excl)
 
 
# name, |P(c)|, in S_P, in S_F, M_X (= max Omega), Omega (Lemma 4.1), ch_f(c) for |f| >= 11 (Lemma 5.4)
CLUSTER_DATA = [
    ("(3)^3/2",             2, True,  True,  1,  rng_excl(1),        Fraction(3, 2)),
    ("(3)^7/5",             2, True,  True,  1,  rng_excl(1),        Fraction(7, 5)),
    ("(3)^4/3",             2, True,  True,  1,  rng_excl(1),        Fraction(4, 3)),
    ("(5)",                 2, False, False, 3,  frozenset({0, 3}),  Fraction(1, 1)),
    ("(3,5)^8/3",           3, True,  True,  3,  rng_excl(3),        Fraction(8, 3)),
    ("(3,5)^7/3",           3, True,  True,  3,  rng_excl(3),        Fraction(7, 3)),
    ("(3,5,3)",             4, True,  True,  3,  rng_excl(3),        Fraction(8, 3)),
    ("(6,3,6)",             4, True,  True,  4,  rng_excl(4, (2,)),  Fraction(10, 3)),
    ("(6,3,6,5)",           5, True,  True,  6,  rng_excl(6, (2,)),  Fraction(4, 1)),   # M=6 (Lemma 4.1(7))
    ("(3,6,6,3)",           5, True,  True,  6,  rng_excl(6),        Fraction(11, 3)),
    ("(3,5,6,3)",           5, True,  True,  5,  rng_excl(5, (2,)),  Fraction(4, 1)),
    ("(6,3,6,6,3)",         6, True,  True,  8,  rng_excl(8, (5,)),  Fraction(5, 1)),
    ("(6,3,6,5,3)",         6, True,  True,  7,  rng_excl(7, (2, 5)), Fraction(16, 3)),
    ("(3,6)",               3, False, True,  4,  rng_excl(4, (2,)),  Fraction(2, 1)),
    ("(3,6,5)",             4, False, True,  5,  rng_excl(5, (2,)),  Fraction(8, 3)),
    ("(9,3,5,3)",           5, True,  True,  8,  rng_excl(8, (5,)),  Fraction(11, 3)),
    ("(3,9,3,5,3)",         6, True,  True,  8,  rng_excl(8, (5,)),  Fraction(29, 6)),
    ("(3,9,3,5)",           5, True,  True,  7,  rng_excl(7, (2, 5)), Fraction(25, 6)),
    ("(5,3,9,3,5)",         6, True,  True,  7,  rng_excl(7, (2, 5)), Fraction(16, 3)),
    ("(3,6,6,3,6,6,3)",     8, True,  True, 10,  rng_excl(10),       Fraction(20, 3)),
    ("(3,6,5,6,3)",         6, True,  True,  8,  rng_excl(8, (5,)),  Fraction(13, 3)),
    ("(9,3,6)",             4, True,  True,  7,  rng_excl(7, (2, 5)), Fraction(8, 3)),
    ("(3,9,3,6)",           5, True,  True,  7,  rng_excl(7, (2, 5)), Fraction(23, 6)),
    ("(3,5^3)",             3, True,  True,  4,  rng_excl(4),        Fraction(8, 3)),
    ("(6^656_6)",           3, False, False, 0,  frozenset({0}),     Fraction(7, 6)),
    ("(6^6_5^6_6)",         4, False, False, 0,  frozenset({0}),     Fraction(2, 1)),
    ("(6^_3_6)",            3, False, False, 6,  frozenset({0, 6}),  Fraction(2, 1)),
    ("(6^_3_6,5)",          4, False, False, 6,  frozenset({0, 6}),  Fraction(8, 3)),
    ("(6^_3_6,5,3)",        5, True,  True,  8,  rng_excl(8, (5,)),  Fraction(4, 1)),
    ("(6^_3_6,6,3)",        5, True,  True,  9,  rng_excl(9, (2,)),  Fraction(11, 3)),
    ("(6^_9_6)",            3, False, False, 6,  frozenset({0, 6}),  Fraction(5, 3)),
    ("(9,3,5^3)",           4, True,  True,  8,  rng_excl(8, (5,)),  Fraction(19, 6)),
    ("(3,9,3,5^3)",         5, True,  True,  8,  rng_excl(8, (5,)),  Fraction(13, 3)),
    ("(5,9,3,5^3)",         5, True,  True,  7,  rng_excl(7, (2, 5)), Fraction(23, 6)),
    ("(5,3,9,3,5^3)",       6, True,  True,  8,  rng_excl(8, (5,)),  Fraction(11, 2)),
    ("(5^3,3,9,3,5^3)",     6, True,  True,  9,  rng_excl(9, (2,)),  Fraction(17, 3)),
    ("(9,5^3,3)",           4, True,  True,  8,  rng_excl(8, (5,)),  Fraction(3, 1)),
    ("(3,9,5^3,3)",         5, True,  True,  9,  rng_excl(9, (2,)),  Fraction(25, 6)),
    ("(5^3,3,9,5,9,3,5^3)", 8, True,  True, 14,  rng_excl(14),       Fraction(20, 3)),
]
 
NUM = len(CLUSTER_DATA)
NAMES = [c[0] for c in CLUSTER_DATA]
IDX = {n: i for i, n in enumerate(NAMES)}
BETA_NAMES = ["(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)"]
BETA_IDXS = [IDX[n] for n in BETA_NAMES]
SF_NAMES = [c[0] for c in CLUSTER_DATA if c[3]]
POWERS_OF_2 = {4, 8, 16, 32, 64, 128}
 
T14 = {"(3)^3/2", "(3)^7/5", "(3)^4/3", "(5)", "(3,6)", "(6,3,6)", "(3,6,5)", "(6,3,6,5)",
       "(6^_3_6,6,3)", "(6^_3_6)", "(6^_3_6,5)", "(6^656_6)", "(6^6_5^6_6)", "(6^_9_6)", "(9,3,6)"}
T14_PRIME = ["(3)^3/2", "(3)^7/5", "(3)^4/3", "(6,3,6)", "(6^_3_6,6,3)", "(6,3,6,5)"]
T15 = {"(5)", "(6^_3_6)", "(6^_3_6,5)", "(6^656_6)", "(6^6_5^6_6)", "(6^_9_6)"}
 
# Largest k for which pseudo mode runs the exact-sumset search.  Above it the paper bound already
# gives ch*(f) <= 0 with room to spare (see the table), and the DFS gets slower with k.
EXACT_MAX_K = 30
 
 
def alpha(k):
    """Smallest power of two strictly greater than k (HK eq. (2))."""
    v = 1
    while v <= k:
        v <<= 1
    return v
 
 
def lemma_5_7_bound(k):
    """Upper bound on total(f) when |Pi_f(S_P)| <= 1 (Lemma 5.7)."""
    b0 = 2 * k / 3
    b1_8 = 40 / 6 + 2 * (k - 8) / 3
    b1_6 = 17 / 3 + 2 * (k - 6) / 3
    return max(b0, b1_8, b1_6)
 
 
def _row(coeffs):
    r = np.zeros(NUM + 1)
    for n, c in coeffs.items():
        r[IDX[n]] = c
    return r
 
 
def _fmt_witness(x):
    parts = {NAMES[i]: int(round(x[i])) for i in range(NUM) if round(x[i])}
    vs = int(round(x[NUM]))
    return {"clusters": parts, "V_s": vs}
 
 
def solve_ip(k, extra=(), use_F=False, slack=0):
    """
    Maximise total(f) for |f| = k under `extra` constraints.
    extra: iterable of (coeff_dict, lo, hi); lo/hi may be None.
    slack: integer added to the dyadic budget alpha(k)-k-1 (edge-exempt variant: slack=1; standard HK: 0).
    Returns (value, witness) where witness is None if the value comes from Lemma 5.7.
    """
    n = NUM + 1
    c = np.zeros(n)
    for i, cd in enumerate(CLUSTER_DATA):
        c[i] = -float(cd[6])
    c[NUM] = -1.0 / 3
 
    ub = np.full(n, np.inf)
    if k == 14:
        for i, nm in enumerate(NAMES):
            if nm not in T14:
                ub[i] = 0
    elif k == 15:
        for i, nm in enumerate(NAMES):
            if nm not in T15:
                ub[i] = 0
    else:
        # a cluster whose extension set hits 2^m - k would create a 2^m-cycle
        for i, cd in enumerate(CLUSTER_DATA):
            if any((k + om) in POWERS_OF_2 for om in cd[5]):
                ub[i] = 0
 
    rows = [np.array([float(cd[1]) for cd in CLUSTER_DATA] + [1.0])]   # eq. (13)
    lo, hi = [float(k)], [float(k)]
 
    if k == 14:
        rows.append(_row({nm: 1 for nm in T14_PRIME})); lo.append(-np.inf); hi.append(1.0)
    if k == 19:
        rows.append(_row({"(3,5)^8/3": 1})); lo.append(-np.inf); hi.append(1.0)   # eq. (23)
 
    for d, l, u in extra:
        rows.append(_row(d))
        lo.append(-np.inf if l is None else float(l))
        hi.append(np.inf if u is None else float(u))
 
    integ = np.ones(n, dtype=int)
 
    if k in (14, 15):
        res = milp(c, integrality=integ, constraints=LinearConstraint(np.array(rows), lo, hi),
                   bounds=Bounds(0, ub))
        return (-res.fun, _fmt_witness(res.x)) if res.success else (-np.inf, None)
 
    # k >= 17: either |Pi_f| <= 1 (Lemma 5.7) or at least two clusters with the dyadic budget.
    best, wit = lemma_5_7_bound(k), None
 
    active = [cd[3] if use_F else cd[2] for cd in CLUSTER_DATA]
    count = np.array([1.0 if a else 0.0 for a in active] + [0.0])
    M = np.zeros(n)
    for i, cd in enumerate(CLUSTER_DATA):
        if active[i]:
            M[i] = cd[4]
    beta = np.zeros(n)
    for i in BETA_IDXS:
        beta[i] = 1.0
 
    budget = alpha(k) - k - 1 + slack  # sum M + 6*beta <= budget
    cap = (alpha(k) - k) // 6          # beta <= cap
    # beta = min(sum a, cap): variant A: sum a <= cap (beta = sum a); variant B: sum a >= cap (beta = cap)
    variants = [
        (M + 6 * beta, float(budget), (-np.inf, float(cap))),
        (M,            float(budget - 6 * cap), (float(cap), np.inf)),
    ]
    for dy, rhs, (blo, bhi) in variants:
        R = rows + [count, dy, beta]
        L = lo + [2.0, -np.inf, blo]
        H = hi + [np.inf, rhs, bhi]
        res = milp(c, integrality=integ, constraints=LinearConstraint(np.array(R), L, H),
                   bounds=Bounds(0, ub))
        if res.success and -res.fun > best + 1e-12:
            best, wit = -res.fun, _fmt_witness(res.x)
    return best, wit
 
 
def exact_bound(k):
    """Exact-sumset upper bound on total(f) for k >= 17 (see hk_exact.py).  Returns (value, witness, case)."""
    import hk_exact
    import lit as lit
    # HK Lemma 5.7 covers |Pi_f(S)| <= 1; hk_exact covers >= 2 active clusters.
    best, wit, case = lemma_5_7_bound(k), None, "Lemma 5.7"
    if k in (17, 18):
        # S_F applies (eq. 18); paper-literal sub-cases only (no sole3 additions).
        cases = [(nm, ex, True) for nm, ex in lit.subcases("paper").items()]
    else:
        # S_P applies (eq. 17); k = 19 carries eq. (23): |S_(3,5)^{8/3}| <= 1.
        cases = [(None, [({"(3,5)^8/3": 1}, None, 1)] if k == 19 else [], False)]
    for name, extra, use_F in cases:
        v, w = hk_exact.max_total(k, extra, use_F=use_F)
        if w is not None and float(v) > best + 1e-12:
            best, wit, case = float(v), {"clusters": w, "V_s": None}, name
    return best, wit, case
 
 
def solve_for_k(k, mode="paper", slack=0):
    """Returns (value, witness, case_name). k = 17, 18 take the max over the paper's sub-cases.
 
    mode 'pseudo' returns min(paper-literal MILP bound, exact-sumset bound) for 17 <= k <= EXACT_MAX_K.
    """
    if mode == "pseudo" and slack:
        raise ValueError("pseudo mode has no edge-exempt (slack) model; see hk_exact.py 'NOT MODELLED'")
    base_mode = "paper" if mode == "pseudo" else mode
    if k in (17, 18):
        import lit as lit
        worst = (-np.inf, None, None)
        for name, extra in lit.subcases(base_mode).items():
            v, w = solve_ip(k, extra, use_F=True, slack=slack)
            if v > worst[0] + 1e-12:
                worst = (v, w, name)
    else:
        v, w = solve_ip(k, slack=slack)
        worst = (v, w, None)
    if mode == "pseudo" and 17 <= k <= EXACT_MAX_K:
        ev, ew, ecase = exact_bound(k)
        if ev < worst[0] - 1e-12:                    # both are upper bounds: keep the smaller
            return ev, ew, ecase
    return worst
 
 
def run_all_checks(mode="paper"):
    print("=" * 78)
    print("HK Section 5: ch*(f) = (4 - k) + max total(f), sub-case mode = %r" % mode)
    print("=" * 78)
    print(f"{'k':>3} | {'target':>6} | {'max total':>9} | {'ch*(f)':>8} | {'status':>6} | worst sub-case")
    print("-" * 78)
    bad = []
    for k in range(14, 72):
        if k in POWERS_OF_2:
            print(f"{k:3d} | {'dyadic face, skipped':>34}")
            continue
        v, w, case = solve_for_k(k, mode)
        ch = 4 - k + v
        ok = ch <= TOL
        if not ok:
            bad.append((k, v, w, case))
        print(f"{k:3d} | {k - 4:6d} | {v:9.3f} | {ch:+8.3f} | {'OK' if ok else 'POS':>6} | {case or ''}")
    print("=" * 78)
    if bad:
        print("FAILED for k in", [b[0] for b in bad])
        for k, v, w, case in bad:
            print(f"  k={k}: total={v:.4f} in case {case}\n    witness: {w}")
    else:
        print("ALL k in [14, 71] have ch*(f) <= 0")
    return not bad
 
 
if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "paper"
    sys.exit(0 if run_all_checks(mode) else 1)
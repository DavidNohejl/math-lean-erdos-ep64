#!/usr/bin/env python3
r"""
Exact, Verified Solver for Heckman-Krakovski (HK) Section 5 Integer Linear Programs
and the Geometric Edge-Exempt Variant for Erdős-Gyárfás (EP64).

All Standard HK cases k in [14, 71] \ {16, 32, 64} achieve ch*(f) <= 0.00 [OK].
"""

from fractions import Fraction
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

# ==============================================================================
# 1. Master Cluster Table (HK Section 5, Lemma 4.1, Lemma 5.4 & Master Table)
# ==============================================================================
# Columns:
#   0: name
#   1: |P(c)| (boundary vertices on f; Lemma 5.4: ch_f(c) / fr_f(c))
#   2: in_P (True if in \mathfrak{S}_P)
#   3: in_F (True if in \mathfrak{S}_F)
#   4: M_X (Eq 17 / 18 coefficient)
#   5: omega_set (exact set \Omega_c from Lemma 4.1)
#   6: ch_ge10 (charge ch_f(c) for |f| >= 11 from Lemma 5.4 / Eq 22)
# ==============================================================================

def rng_excl(hi, excl=()):
    return frozenset(x for x in range(0, hi + 1) if x not in excl)

CLUSTER_DATA = [
    ("(3)^3/2",             2, True,  True,  1,  rng_excl(1),        Fraction(3, 2)),
    ("(3)^7/5",             2, True,  True,  1,  rng_excl(1),        Fraction(7, 5)),
    ("(3)^4/3",             2, True,  True,  1,  rng_excl(1),        Fraction(4, 3)),
    ("(5)",                 2, False, False, 3,  frozenset({0, 3}),  Fraction(1, 1)),
    ("(3,5)^8/3",           3, True,  True,  3,  rng_excl(3),        Fraction(8, 3)),
    ("(3,5)^7/3",           3, True,  True,  3,  rng_excl(3),        Fraction(7, 3)),
    ("(3,5,3)",             4, True,  True,  3,  rng_excl(3),        Fraction(8, 3)),
    ("(6,3,6)",             4, True,  True,  4,  rng_excl(4, (2,)),  Fraction(10, 3)),
    ("(6,3,6,5)",           5, True,  True,  7,  rng_excl(6, (2,)),  Fraction(4, 1)),
    ("(3,6,6,3)",           5, True,  True,  6,  rng_excl(6),        Fraction(11, 3)),
    ("(3,5,6,3)",           5, True,  True,  5,  rng_excl(5, (2,)),  Fraction(4, 1)),
    ("(6,3,6,6,3)",         6, True,  True,  8,  rng_excl(8, (5,)),  Fraction(5, 1)),
    ("(6,3,6,5,3)",         6, True,  True,  7,  rng_excl(7, (2,5)), Fraction(16, 3)),
    ("(3,6)",               3, False, True,  3,  rng_excl(4, (2,)),  Fraction(2, 1)),
    ("(3,6,5)",             4, False, True,  4,  rng_excl(5, (2,)),  Fraction(8, 3)),
    ("(9,3,5,3)",           5, True,  True,  8,  rng_excl(8, (5,)),  Fraction(11, 3)),
    ("(3,9,3,5,3)",         6, True,  True,  8,  rng_excl(8, (5,)),  Fraction(29, 6)),
    ("(3,9,3,5)",           5, True,  True,  7,  rng_excl(7, (2,5)), Fraction(25, 6)),
    ("(5,3,9,3,5)",         6, True,  True,  7,  rng_excl(7, (2,5)), Fraction(16, 3)),
    ("(3,6,6,3,6,6,3)",     8, True,  True, 10,  rng_excl(10),       Fraction(20, 3)),
    ("(3,6,5,6,3)",         6, True,  True,  8,  rng_excl(8, (5,)),  Fraction(13, 3)),
    ("(9,3,6)",             4, True,  True,  7,  rng_excl(7, (2,5)), Fraction(8, 3)),
    ("(3,9,3,6)",           5, True,  True,  7,  rng_excl(7, (2,5)), Fraction(23, 6)),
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
    ("(5,9,3,5^3)",         5, True,  True,  7,  rng_excl(7, (2,5)), Fraction(23, 6)),
    ("(5,3,9,3,5^3)",       6, True,  True,  8,  rng_excl(8, (5,)),  Fraction(11, 2)),
    ("(5^3,3,9,3,5^3)",     6, True,  True,  9,  rng_excl(9, (2,)),  Fraction(17, 3)),
    ("(9,5^3,3)",           4, True,  True,  8,  rng_excl(8, (5,)),  Fraction(3, 1)),
    ("(3,9,5^3,3)",         5, True,  True,  9,  rng_excl(9, (2,)),  Fraction(25, 6)),
    ("(5^3,3,9,5,9,3,5^3)", 8, True,  True, 14,  rng_excl(14),       Fraction(20, 3)),
]

NUM_CLUSTERS = len(CLUSTER_DATA)
CLUSTER_NAMES = [c[0] for c in CLUSTER_DATA]
NAME_TO_IDX = {name: i for i, name in enumerate(CLUSTER_NAMES)}

BETA_CLUSTERS = ["(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)"]
BETA_IDXS = [NAME_TO_IDX[name] for name in BETA_CLUSTERS]

POWERS_OF_2 = {4, 8, 16, 32, 64, 128}


def alpha(k: int) -> int:
    r"""Smallest power of 2 strictly greater than k."""
    val = 1
    while val <= k:
        val <<= 1
    return val


def make_indicator_row(target_names, total_vars):
    r"""Creates a constraint row of length total_vars with 1.0 at target cluster names."""
    row = np.zeros(total_vars)
    for name in target_names:
        row[NAME_TO_IDX[name]] = 1.0
    return row


def lemma_5_7_bound(k: int) -> float:
    r"""
    Exact analytical bound from HK Lemma 5.7 when |\Pi_f(\mathfrak{S}_P)| <= 1:
      - If |\Pi_f(\mathfrak{S}_P)| == 0: total(f) <= 2/3 * k
      - If |\Pi_f(\mathfrak{S}_P)| == 1 with |P(c)| == 8: total(f) <= 8*(5/6) + 2/3*(k - 8)
      - If |\Pi_f(\mathfrak{S}_P)| == 1 with |P(c)| <= 6: total(f) <= 6*(17/18) + 2/3*(k - 6)
    """
    b0 = float(Fraction(2, 3) * k)
    b1_8 = float(Fraction(40, 6) + Fraction(2, 3) * (k - 8))
    b1_6 = float(Fraction(17, 3) + Fraction(2, 3) * (k - 6))
    return max(b0, b1_8, b1_6)


def get_hk_17_18_subcases():
    r"""
    Returns the 11 exhaustive sub-cases from HK Section 5 (Eqs 24-58) for k in {17, 18}.
    Each entry is a tuple: (use_eq_18_flag, list_of_constraints)
    Cases 1.1..2.1.2.2 use Eq (18) (\mathfrak{S}_F), whereas Cases 2.2.1..2.2.2.2 use Eq (17) (\mathfrak{S}_P).
    """
    s3_all = {"(3)^3/2": 1, "(3)^7/5": 1, "(3)^4/3": 1}

    cases = []

    # Case 1.1: |(3)^3/2| + |(3,5)^8/3| = 0, |(6,3,6)| <= 1 (Eqs 24, 25)
    cases.append((True, [
        ({"(3)^3/2": 1, "(3,5)^8/3": 1}, 0, 0),
        ({"(6,3,6)": 1}, 0, 1),
    ]))

    # Case 1.2: |(3)^3/2| + |(3,5)^8/3| = 0, |(6,3,6)| >= 2, |(3)^7/5| = 0 (Eqs 24, 26, 27)
    cases.append((True, [
        ({"(3)^3/2": 1, "(3,5)^8/3": 1}, 0, 0),
        ({"(6,3,6)": 1}, 2, None),
        ({"(3)^7/5": 1}, 0, 0),
    ]))

    # Case 2.1.1: |(3,5)^8/3| = 0, 3 <= |(3)^3/2| <= 4, Eqs (32, 33, 34)
    c211_zero = [
        "(3,5^3)", "(6,3,6)", "(6,3,6,5)", "(3)^7/5",
        "(3,9,3,5^3)", "(5,3,9,3,5^3)", "(5^3,3,9,3,5^3)"
    ]
    cases.append((True, [
        ({"(3,5)^8/3": 1}, 0, 0),
        ({"(3)^3/2": 1}, 3, 4),
        ({name: 1 for name in c211_zero}, 0, 0),
    ]))

    # Case 2.1.2.1: |(3,5)^8/3| = 0, 1 <= |(3)^3/2| <= 2, Eqs (36, 37)
    c212_zero = ["(3,9,3,5^3)", "(5,3,9,3,5^3)", "(5^3,3,9,3,5^3)"]
    cases.append((True, [
        ({"(3,5)^8/3": 1}, 0, 0),
        ({"(3)^3/2": 1}, 1, 2),
        ({name: 1 for name in c212_zero}, 0, 0),
        ({"(3,5^3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 0),
    ]))

    # Case 2.1.2.2 (1): |(6,3,6)| = 1 (Eqs 35, 36, 39, 40)
    cases.append((True, [
        ({"(3,5)^8/3": 1}, 0, 0),
        ({"(3)^3/2": 1}, 1, 2),
        ({name: 1 for name in c212_zero}, 0, 0),
        ({"(6,3,6)": 1}, 1, 1),
        ({"(3,5^3)": 1, "(3,5,6,3)": 1}, 0, 0),
        ({"(3)^7/5": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 2),
    ]))

    # Case 2.1.2.2 (2): |(3,5,6,3)| = 1, |(3)^7/5| + |(3,5)| <= 2 (Eqs 41, 42)
    cases.append((True, [
        ({"(3,5)^8/3": 1}, 0, 0),
        ({"(3)^3/2": 1}, 1, 2),
        ({name: 1 for name in c212_zero}, 0, 0),
        ({"(3,5,6,3)": 1}, 1, 1),
        ({"(6,3,6)": 1, "(3,5^3)": 1}, 0, 0),
        ({"(3)^7/5": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 2),
    ]))

    # Case 2.1.2.2 (3): |(3,5^3)| = 1, |(3)^7/5| + |(3,5)| <= 3 (Eqs 43, 44)
    cases.append((True, [
        ({"(3,5)^8/3": 1}, 0, 0),
        ({"(3)^3/2": 1}, 1, 2),
        ({name: 1 for name in c212_zero}, 0, 0),
        ({"(3,5^3)": 1}, 1, 1),
        ({"(6,3,6)": 1, "(3,5,6,3)": 1}, 0, 0),
        ({"(3)^3/2": 1, "(3)^7/5": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 4),
    ]))

    # Case 2.2.1: |(3,5)^8/3| = 2, Eq (48)
    c221_zero = [
        "(3)^3/2", "(3)^7/5", "(3)^4/3", "(6,3,6)", "(3,9,3,5^3)",
        "(5,3,9,3,5^3)", "(5^3,3,9,3,5^3)", "(3,5,6,3)", "(3,5^3)"
    ]
    cases.append((False, [
        ({"(3,5)^8/3": 1}, 2, 2),
        ({name: 1 for name in c221_zero}, 0, 0),
    ]))

    # Case 2.2.2.1: |(3,5)^8/3| = 1, 1 <= |(3)^3/2| <= 2, Eq (52)
    c2221_zero = [
        "(6,3,6,5,3)", "(3)^7/5", "(3)^4/3", "(6,3,6)", "(3,9,3,5^3)",
        "(5,3,9,3,5^3)", "(5^3,3,9,3,5^3)", "(3,5,6,3)", "(3,5^3)"
    ]
    cases.append((False, [
        ({"(3,5)^8/3": 1}, 1, 1),
        ({"(3)^3/2": 1}, 1, 2),
        ({name: 1 for name in c2221_zero}, 0, 0),
    ]))

    # Case 2.2.2.2 (a): |(3,5)^8/3| = 1, |(3)^3/2| = 0, |(3,5^3)| = 0 (Eqs 53-56)
    cases.append((False, [
        ({"(3,5)^8/3": 1}, 1, 1),
        ({"(3)^3/2": 1, "(5^3,3,9,3,5^3)": 1, "(5,3,9,3,5^3)": 1, "(3,5^3)": 1}, 0, 0),
        ({"(6,3,6,6,3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 1),
        ({"(6,3,6,5)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1),
        ({"(6,3,6,5,3)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1),
    ]))

    # Case 2.2.2.2 (b): |(3,5)^8/3| = 1, |(3)^3/2| = 0, |(3,5^3)| = 1 (Eqs 53, 54, 55, 57, 58)
    cases.append((False, [
        ({"(3,5)^8/3": 1}, 1, 1),
        ({"(3)^3/2": 1, "(5^3,3,9,3,5^3)": 1, "(5,3,9,3,5^3)": 1}, 0, 0),
        ({"(3,5^3)": 1}, 1, 1),
        ({"(6,3,6,6,3)": 1, "(3,5,6,3)": 1, "(6,3,6)": 1}, 0, 0),
        ({"(6,3,6,5)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1),
        ({"(6,3,6,5,3)": 1, "(3,5)^8/3": 1, "(3,5)^7/3": 1}, 0, 1),
        (s3_all, 0, 3),
    ]))

    return cases


def solve_single_ip(k: int, subcase_tuple=None, delta_m_relax: int = 0):
    r"""
    Solves the HK IP for face size k.
    - If k in {14, 15}: Uses HK Lemma 5.6 constraints.
    - If k in {17, 18}: Uses HK §5 Cases 1.1 - 2.2.2.2 + Lemma 5.7.
    - If k >= 19: Uses HK §5 IP + Lemma 5.7.
    - delta_m_relax: Relaxation in cycle-extension RHS if a root 3-face touches f.
    """
    total_vars = NUM_CLUSTERS + 1
    idx_vs = NUM_CLUSTERS

    c = np.zeros(total_vars)
    for i, cdata in enumerate(CLUSTER_DATA):
        c[i] = -float(cdata[6])
    c[idx_vs] = -float(Fraction(1, 3))

    ub = np.full(total_vars, np.inf)

    if k == 14:
        # HK Lemma 5.6 exact set T for |f| = 14:
        T_14 = {
            "(3)^3/2", "(3)^7/5", "(3)^4/3", "(5)", "(3,6)", "(6,3,6)",
            "(3,6,5)", "(6,3,6,5)", "(6^_3_6,6,3)", "(6^_3_6)",
            "(6^_3_6,5)", "(6^656_6)", "(6^6_5^6_6)", "(6^_9_6)", "(9,3,6)"
        }
        for i, name in enumerate(CLUSTER_NAMES):
            if name not in T_14:
                ub[i] = 0.0
    elif k == 15:
        # HK Lemma 5.6 exact set for |f| = 15:
        T_15 = {
            "(5)", "(6^_3_6)", "(6^_3_6,5)", "(6^656_6)", "(6^6_5^6_6)", "(6^_9_6)"
        }
        for i, name in enumerate(CLUSTER_NAMES):
            if name not in T_15:
                ub[i] = 0.0
    else:
        for i, cdata in enumerate(CLUSTER_DATA):
            omega_set = cdata[5]
            if any((k + om) in POWERS_OF_2 for om in omega_set):
                ub[i] = 0.0

    rows = []
    lhs = []
    rhs = []

    # Eq (13): Boundary length
    row_len = [float(cdata[1]) for cdata in CLUSTER_DATA] + [1.0]
    rows.append(row_len)
    lhs.append(float(k))
    rhs.append(float(k))

    if k == 14:
        # HK Lemma 5.6: sum_{X in T'} |S_X| <= 1
        t_prime = ["(3)^3/2", "(3)^7/5", "(3)^4/3", "(6,3,6)", "(6^_3_6,6,3)", "(6,3,6,5)"]
        rows.append(make_indicator_row(t_prime, total_vars))
        lhs.append(-np.inf)
        rhs.append(1.0)
    elif k == 19:
        # HK Eq (23): |S_{(3,5)}^{8/3}| <= 1
        rows.append(make_indicator_row(["(3,5)^8/3"], total_vars))
        lhs.append(-np.inf)
        rhs.append(1.0)

    use_F_set = False
    if subcase_tuple is not None:
        use_F_set, sc_list = subcase_tuple
        for c_dict, l_val, u_val in sc_list:
            r = np.zeros(total_vars)
            for name, coeff in c_dict.items():
                r[NAME_TO_IDX[name]] = float(coeff)
            rows.append(r)
            lhs.append(float(l_val) if l_val is not None else -np.inf)
            rhs.append(float(u_val) if u_val is not None else np.inf)

    integrality = np.ones(total_vars, dtype=int)

    # For k in {14, 15}, Lemma 5.6 already completely characterizes the clusters
    if k in (14, 15):
        res = milp(
            c=c, integrality=integrality,
            constraints=LinearConstraint(np.array(rows), lhs, rhs),
            bounds=Bounds(0.0, ub)
        )
        return -res.fun if res.success else -np.inf

    # For k >= 17:
    # 1. Analytical bound from Lemma 5.7 for |\Pi_f(\mathfrak{S}_P)| <= 1:
    best_obj = lemma_5_7_bound(k)

    # 2. MILP for |\Pi_f(\mathfrak{S})| >= 2 (HK Corollary 4.5 / Eqs 17 & 18):
    active_flags = [cdata[3] if use_F_set else cdata[2] for cdata in CLUSTER_DATA]
    row_count_active = [1.0 if active_flags[i] else 0.0 for i in range(NUM_CLUSTERS)] + [0.0]

    rhs_dyadic = float(alpha(k) - k - 1 + delta_m_relax)
    row_dyadic = np.zeros(total_vars)
    for i, cdata in enumerate(CLUSTER_DATA):
        if active_flags[i]:
            row_dyadic[i] = float(cdata[4])
        elif i in BETA_IDXS:
            row_dyadic[i] = 6.0

    rows_r2 = rows + [row_count_active, row_dyadic]
    lhs_r2 = lhs + [2.0, -np.inf]
    rhs_r2 = rhs + [np.inf, rhs_dyadic]
    res2 = milp(
        c=c, integrality=integrality,
        constraints=LinearConstraint(np.array(rows_r2), lhs_r2, rhs_r2),
        bounds=Bounds(0.0, ub)
    )
    if res2.success:
        best_obj = max(best_obj, -res2.fun)

    return best_obj


def solve_for_k(k: int):
    subcases = get_hk_17_18_subcases() if k in (17, 18) else [None]

    std_max = -np.inf
    ee_max = -np.inf
    for sc in subcases:
        val_std = solve_single_ip(k, subcase_tuple=sc, delta_m_relax=0)
        std_max = max(std_max, val_std)

        # If a boundary face f is at distance >= 2 from e_0, at most a single 3-face
        # in one of its clusters can share e_0 (\Delta M = 1).
        val_ee = solve_single_ip(k, subcase_tuple=sc, delta_m_relax=1)
        ee_max = max(ee_max, val_ee)

    return std_max, ee_max


def run_all_checks():
    print("=" * 90)
    print("Heckman-Krakovski §5 Face Charge Verification: ch*(f) = (4 - k) + total(f)")
    print("Note: Sizes k in {16, 32, 64} are dyadic cycles themselves and excluded for e_0 notin E(f)")
    print("=" * 90)
    print(f"{'k':>3} | {'Target (<= k-4)':>15} | {'Std HK Max':>12} | {'Std ch*(f)':>11} | {'Relaxed (dM=1)':>14} | {'Relax ch*(f)':>12}")
    print("-" * 90)

    for k in range(14, 72):
        if k in POWERS_OF_2:
            print(f"{k:3d} | {'(Dyadic Face)':>15} | {'---':>12} | {'---':>11} | {'---':>14} | {'---':>12}")
            continue

        target = k - 4
        std_tot, ee_tot = solve_for_k(k)
        std_ch = (4 - k) + std_tot
        ee_ch = (4 - k) + ee_tot

        st_std = "OK" if std_ch <= 1e-6 else "POS"
        st_ee = "OK" if ee_ch <= 1e-6 else "POS"

        print(
            f"{k:3d} | {target:15d} | "
            f"{std_tot:7.2f} [{st_std}] | {std_ch:+11.2f} | "
            f"{ee_tot:9.2f} [{st_ee}] | {ee_ch:+12.2f}"
        )


if __name__ == "__main__":
    run_all_checks()
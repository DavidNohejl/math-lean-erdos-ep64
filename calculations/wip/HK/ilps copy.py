#!/usr/bin/env python3
"""
Solver for Heckman-Krakovski (HK) Section 5 Integer Linear Programs
and the Edge-Exempt Discharging Variant for Erdős-Gyárfás (EP64).

Reference:
- Christopher Carl Heckman & Roi Krakovski (2013):
  "Erdős-Gyárfás Conjecture for Cubic Planar Graphs", Section 5.
"""

from fractions import Fraction
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

# ==============================================================================
# 1. Master Cluster Definition Table (Heckman & Krakovski, Table at end of §5)
# ==============================================================================
# (name, P_len, in_P, in_F, M_X, ch_ge10, ch_9)
CLUSTER_DATA = [
    ("(3)^3/2",           2, True,  True,  1,  Fraction(3, 2),  Fraction(1, 1)),
    ("(3)^7/5",           2, True,  True,  1,  Fraction(7, 5),  Fraction(1, 1)),
    ("(3)^4/3",           2, True,  True,  1,  Fraction(4, 3),  Fraction(1, 1)),
    ("(5)",               2, False, False, 3,  Fraction(1, 1),  Fraction(1, 1)),
    ("(3,5)^8/3",         3, True,  True,  3,  Fraction(8, 3),  Fraction(2, 1)),
    ("(3,5)^7/3",         3, True,  True,  3,  Fraction(7, 3),  Fraction(2, 1)),
    ("(3,5,3)",           4, True,  True,  3,  Fraction(8, 3),  Fraction(7, 3)),
    ("(6,3,6)",           4, True,  True,  4,  Fraction(10, 3), Fraction(8, 3)),
    ("(6,3,6,5)",         5, True,  True,  6,  Fraction(4, 1),  Fraction(4, 1)),
    ("(3,6,6,3)",         5, True,  True,  6,  Fraction(11, 3), Fraction(3, 1)),
    ("(3,5,6,3)",         5, True,  True,  5,  Fraction(4, 1),  Fraction(10, 3)),
    ("(6,3,6,6,3)",       6, True,  True,  8,  Fraction(5, 1),  Fraction(5, 1)),
    ("(6,3,6,5,3)",       6, True,  True,  7,  Fraction(16, 3), Fraction(16, 3)),
    ("(3,6)",             3, False, True,  4,  Fraction(2, 1),  Fraction(5, 3)),
    ("(3,6,5)",           4, False, True,  5,  Fraction(8, 3),  Fraction(7, 3)),
    ("(9,3,5,3)",         5, True,  True,  8,  Fraction(11, 3), Fraction(11, 3)),
    ("(3,9,3,5,3)",       6, True,  True,  8,  Fraction(29, 6), Fraction(29, 6)),
    ("(3,9,3,5)",         5, True,  True,  7,  Fraction(25, 6), Fraction(25, 6)),
    ("(5,3,9,3,5)",       6, True,  True,  7,  Fraction(16, 3), Fraction(16, 3)),
    ("(3,6,6,3,6,6,3)",   8, True,  True, 10,  Fraction(20, 3), Fraction(20, 3)),
    ("(3,6,5,6,3)",       6, True,  True,  8,  Fraction(13, 3), Fraction(13, 3)),
    ("(9,3,6)",           4, True,  True,  7,  Fraction(8, 3),  Fraction(8, 3)),
    ("(3,9,3,6)",         5, True,  True,  7,  Fraction(23, 6), Fraction(23, 6)),
    ("(3,5^3)",           3, True,  True,  4,  Fraction(8, 3),  Fraction(2, 1)),
    ("(6^656_6)",         3, False, False, 0,  Fraction(7, 6),  Fraction(7, 6)),
    ("(6^6_5^6_6)",       4, False, False, 0,  Fraction(2, 1),  Fraction(2, 1)),
    ("(6^_3_6)",          3, False, False, 6,  Fraction(2, 1),  Fraction(2, 1)),
    ("(6^_3_6,5)",        4, False, False, 6,  Fraction(8, 3),  Fraction(8, 3)),
    ("(6^_3_6,5,3)",      5, True,  True,  8,  Fraction(4, 1),  Fraction(4, 1)),
    ("(6^_3_6,6,3)",      5, True,  True,  9,  Fraction(11, 3), Fraction(11, 3)),
    ("(6^_9_6)",          3, False, False, 6,  Fraction(5, 3),  Fraction(5, 3)),
    ("(9,3,5^3)",         4, True,  True,  8,  Fraction(19, 6), Fraction(19, 6)),
    ("(3,9,3,5^3)",       5, True,  True,  8,  Fraction(13, 3), Fraction(13, 3)),
    ("(5,9,3,5^3)",       5, True,  True,  7,  Fraction(23, 6), Fraction(23, 6)),
    ("(5,3,9,3,5^3)",     6, True,  True,  8,  Fraction(11, 2), Fraction(11, 2)),
    ("(5^3,3,9,3,5^3)",   6, True,  True,  9,  Fraction(17, 3), Fraction(17, 3)),
    ("(9,5^3,3)",         4, True,  True,  8,  Fraction(3, 1),  Fraction(3, 1)),
    ("(3,9,5^3,3)",       5, True,  True,  9,  Fraction(25, 6), Fraction(25, 6)),
    ("(5^3,3,9,5,9,3,5^3)", 8, True, True, 14, Fraction(20, 3), Fraction(20, 3)),
]

NUM_CLUSTERS = len(CLUSTER_DATA)
CLUSTER_NAMES = [c[0] for c in CLUSTER_DATA]
NAME_TO_IDX = {name: i for i, name in enumerate(CLUSTER_NAMES)}


def alpha(k: int) -> int:
    """Smallest power of 2 strictly greater than k: 2^(floor(log2(k)) + 1)."""
    val = 1
    while val <= k:
        val <<= 1
    return val


def solve_hk_ip(k: int, edge_exempt: bool = False, case_constraints=None):
    """
    Formulates and solves the ILP for face size k in {14, ..., 71}.

    Variables:
      x[0 ... NUM_CLUSTERS - 1]: Integer counts of cluster variables S_X >= 0
      x[NUM_CLUSTERS]:          Integer count of slack vertices |V_s| >= 0
    """
    total_vars = NUM_CLUSTERS + 1
    idx_vs = NUM_CLUSTERS

    # 1. Objective: Maximize total(f)
    c = np.zeros(total_vars)
    for i, cdata in enumerate(CLUSTER_DATA):
        ch = cdata[5] if k >= 10 else cdata[6]
        c[i] = -float(ch)
    c[idx_vs] = -float(Fraction(1, 3))

    constraints_rows = []
    lhs_bounds = []
    rhs_bounds = []

    # 2. Constraint (13): Boundary Face Length
    row_13 = np.zeros(total_vars)
    for i, cdata in enumerate(CLUSTER_DATA):
        row_13[i] = cdata[1]
    row_13[idx_vs] = 1.0
    constraints_rows.append(row_13)
    lhs_bounds.append(float(k))
    rhs_bounds.append(float(k))

    # 3. Dyadic Cycle Avoidance Vector (defined unconditionally)
    active_set = [cdata[3] for cdata in CLUSTER_DATA] if k in (17, 18) else [cdata[2] for cdata in CLUSTER_DATA]
    rhs_dyadic = alpha(k) - k - 1

    row_dyadic = np.zeros(total_vars)
    for i, cdata in enumerate(CLUSTER_DATA):
        if active_set[i]:
            row_dyadic[i] = cdata[4]

    # 4. Optional case-specific constraints
    if case_constraints:
        for row_dict, lb, ub in case_constraints:
            row = np.zeros(total_vars)
            for var_name, coeff in row_dict.items():
                if var_name == "|V_s|":
                    row[idx_vs] = coeff
                else:
                    row[NAME_TO_IDX[var_name]] = coeff
            constraints_rows.append(row)
            lhs_bounds.append(float(lb) if lb is not None else -np.inf)
            rhs_bounds.append(float(ub) if ub is not None else np.inf)

    integrality = np.ones(total_vars, dtype=int)
    bounds = Bounds(lb=0.0, ub=np.inf)

    # 5. Solve via MILP
    if not edge_exempt:
        # Standard HK
        A = np.array(constraints_rows + [row_dyadic])
        constraints = LinearConstraint(
            A,
            lhs_bounds + [-np.inf],
            rhs_bounds + [float(rhs_dyadic)]
        )
        res = milp(c=c, integrality=integrality, constraints=constraints, bounds=bounds)
        if not res.success:
            return None, "Infeasible"
        return -res.fun, res.x
    else:
        # Edge-Exempt Variant:
        # At most one cluster c_0 along \partial f contains the exempt edge e_0.
        overall_max = -np.inf
        best_sol = None

        # Case A: e_0 is within the slack boundary vertices V_s
        A_a = np.array(constraints_rows + [row_dyadic])
        constraints_a = LinearConstraint(
            A_a,
            lhs_bounds + [-np.inf],
            rhs_bounds + [float(rhs_dyadic)]
        )
        res_a = milp(c=c, integrality=integrality, constraints=constraints_a, bounds=bounds)
        if res_a.success and -res_a.fun > overall_max:
            overall_max = -res_a.fun
            best_sol = res_a.x

        # Case B: e_0 is contained inside cluster candidate idx_c (S[idx_c] >= 1)
        for idx_c in range(NUM_CLUSTERS):
            if not active_set[idx_c]:
                continue

            m_exempt = CLUSTER_DATA[idx_c][4]
            rhs_mod = rhs_dyadic + m_exempt

            A_exempt = np.array(constraints_rows + [row_dyadic])
            constraints_exempt = LinearConstraint(
                A_exempt,
                lhs_bounds + [-np.inf],
                rhs_bounds + [float(rhs_mod)]
            )

            branch_bounds = Bounds(
                lb=[1.0 if i == idx_c else 0.0 for i in range(total_vars)],
                ub=np.inf
            )
            res_b = milp(
                c=c,
                integrality=integrality,
                constraints=constraints_exempt,
                bounds=branch_bounds
            )
            if res_b.success and -res_b.fun > overall_max:
                overall_max = -res_b.fun
                best_sol = res_b.x

        if overall_max == -np.inf:
            return None, "Infeasible"
        return overall_max, best_sol


def run_all_checks():
    """Run check for sizes k = 14 .. 71 verifying total(f) <= k - 4 (ch*(f) <= 0)."""
    print("=" * 76)
    print("Verifying Face Charges ch*(f) = (4 - k) + total(f) <= 0 for k in [14, 71]")
    print("=" * 76)

    for k in range(14, 72):
        target = k - 4
        extra = []
        if k == 19:
            extra.append(({"(3,5)^8/3": 1}, 0, 1))

        max_tot, _ = solve_hk_ip(k, edge_exempt=False, case_constraints=extra)
        max_tot_ee, _ = solve_hk_ip(k, edge_exempt=True, case_constraints=extra)

        status_std = "OK (<= k-4)" if max_tot is not None and max_tot <= target + 1e-6 else "FAIL"
        status_ee = "OK (<= k-4)" if max_tot_ee is not None and max_tot_ee <= target + 1e-6 else "FAIL"

        std_str = f"{max_tot:6.2f}" if max_tot is not None else "   N/A"
        ee_str = f"{max_tot_ee:6.2f}" if max_tot_ee is not None else "   N/A"

        print(
            f"k = {k:2d} | Target: <= {target:2d} | "
            f"Std Max: {std_str} [{status_std}] | "
            f"Exempt Max: {ee_str} [{status_ee}]"
        )


if __name__ == "__main__":
    run_all_checks()
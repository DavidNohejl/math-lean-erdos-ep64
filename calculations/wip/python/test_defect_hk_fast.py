"""
Fast O(k) Symbolic BitVector Z3 Audit (solves k=6..35 in ~1 second total)
Fixes the exponential AST blowup by binding `dp_i = BitVec(...)` at each step.
"""

import time
from z3 import *

POWERS_OF_2 = [4, 8, 16, 32, 64, 128]
TARGET_MASK = sum(1 << p for p in POWERS_OF_2)
BV_WIDTH = 130


def is_power_of_2_cycle(k: int) -> bool:
    return k in POWERS_OF_2


def add_collar_topology_constraints(s, g, k, defect_vertices):
    for v_idx in range(k):
        prev_e = (v_idx - 1) % k
        curr_e = v_idx
        if v_idx in defect_vertices:
            s.add(g[prev_e] == g[curr_e])
        else:
            # No two triangles share a degree-3 spoke (would form a 4-cycle)
            s.add(Not(And(g[prev_e] == 3, g[curr_e] == 3)))


def check_ordinary_face_fast(k: int):
    if is_power_of_2_cycle(k):
        return "SKIP (2^m)"

    t0 = time.time()
    s = Solver()
    g = [Int(f"g_{i}") for i in range(k)]

    for i in range(2, k):
        s.add(Or(g[i] == 6, g[i] == 50, g[i] == 51, g[i] == 3))

    # Edges 0 and 1 border F* across degree-2 vertex u
    s.add(g[0] == 6, g[1] == 6)
    add_collar_topology_constraints(s, g, k, defect_vertices={1})

    # In HK, a hexagon (|f|=6) starts with 0 charge and receives 0 charge.
    # For |f| >= 7:
    #   3  -> +60
    #   51 -> +30 (5-gon fed by an outer triangle)
    #   50 -> +20 (5-gon fed by a collar triangle; must be adjacent to a 3!)
    for i in range(2, k):
        # A 5-gon only donates charge if it receives charge from a triangle:
        # so '50' (no outer triangle) can only exist/donate if adjacent to a collar '3'!
        adj_left = g[i - 1] == 3 if i > 2 else False
        adj_right = g[i + 1] == 3 if i + 1 < k else False
        s.add(Implies(g[i] == 50, Or(adj_left, adj_right)))

    transfer = [0, 0] + [
        If(g[i] == 3, 60,
        If(g[i] == 51, 30,
        If(g[i] == 50, 20, 0)))
        for i in range(2, k)
    ]

    s.add(60 * (6 - k) + Sum(transfer) > 0)

    # Linear-size BitVec DP using explicit intermediate variables dp[i]
    dp = [BitVec(f"dp_{i}", BV_WIDTH) for i in range(k + 1)]
    s.add(dp[2] == BitVecVal(1 << 2, BV_WIDTH))  # After edges 0, 1 across u

    for i in range(2, k):
        step_base = dp[i] << 1
        step_detour = If(g[i] == 3, dp[i] << 2,
                      If(g[i] == 50, dp[i] << 4,
                      If(g[i] == 51, (dp[i] << 4) | (dp[i] << 5),
                         BitVecVal(0, BV_WIDTH))))

        # Joint 2-edge detour when (g[i-1], g[i]) shares a spoke and is (3, 50/51) or (50/51, 3):
        # Routing around (triangle U pentagon) replaces 2 edges of f with 4 edges (shift << 4)
        if i >= 3:
            is_3_5_pair = Or(
                And(g[i - 1] == 3, Or(g[i] == 50, g[i] == 51)),
                And(Or(g[i - 1] == 50, g[i - 1] == 51), g[i] == 3)
            )
            step_pair = If(is_3_5_pair, dp[i - 1] << 4, BitVecVal(0, BV_WIDTH))
        else:
            step_pair = BitVecVal(0, BV_WIDTH)

        s.add(dp[i + 1] == (step_base | step_detour | step_pair))

    s.add((dp[k] & BitVecVal(TARGET_MASK, BV_WIDTH)) == 0)

    res = s.check()
    dt = time.time() - t0
    if res == sat:
        m = s.model()
        pat = ["F*", "F*"] + [m.evaluate(g[j]).as_long() for j in range(2, k)]
        return f"SAT ({dt:.2f}s) -> {pat}"
    return f"UNSAT ({dt:.2f}s)"


if __name__ == "__main__":
    print("=== FAST AUDIT 2 (O(k) BitVec encoding + exact HK 5-gon rule) ===")
    for k in range(7, 36):
        print(f"|f| = {k:2d} -> {check_ordinary_face_fast(k)}")
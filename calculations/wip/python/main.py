"""
Upgraded Z3 Audit (v2): Exact HK Pentagon Types (Poor 5 vs Rich 5+)
and No-Adjacent-Triangle Constraints on H = G - e0
"""

from z3 import *

POWERS_OF_2 = [4, 8, 16, 32, 64, 128]
TARGET_MASK = sum(1 << p for p in POWERS_OF_2)
BV_WIDTH = 130


def is_power_of_2_cycle(k: int) -> bool:
    return k in POWERS_OF_2


# Collar gadget codes around a face:
#   6  : face of size >= 6 (transfer = 0,   detours = {+0})
#   50 : poor 5-gon        (transfer = +20, detours = {+3})
#   51 : rich 5-gon (has a triangle on its outer edge)
#                          (transfer = +30, detours = {+3, +4})
#   3  : 3-gon (triangle)  (transfer = +60, detours = {+1})


def add_collar_topology_constraints(s, g, k, defect_vertices):
    """
    defect_vertices: set of vertex indices v_idx where edge (v_idx-1)%k and v_idx
                     meet at a degree-2 vertex (so no spoke edge separates them).
    For all normal degree-3 vertices (v_idx not in defect_vertices):
      - Two 3-gons cannot share a spoke (would form a 4-cycle in H).
      - A 3-gon and a 5-gon sharing a spoke form a 6-cycle (3+5-2=6), and going
        through both gives a combined detour of +3 on a 2-edge span (net +2),
        plus the 5-gon cannot also be a '51' without creating an 8-cycle.
    """
    for v_idx in range(k):
        prev_e = (v_idx - 1) % k
        curr_e = v_idx
        if v_idx in defect_vertices:
            # Across a degree-2 vertex, both edges border the SAME face!
            s.add(g[prev_e] == g[curr_e])
        else:
            # Across a normal degree-3 spoke: no two triangles!
            s.add(Not(And(g[prev_e] == 3, g[curr_e] == 3)))


def check_ordinary_face_v2(k: int):
    if is_power_of_2_cycle(k):
        return "SKIP (2^m)"

    s = Solver()
    g = [Int(f"g_{i}") for i in range(k)]

    # Vertex 1 (between edge 0 and edge 1) is the degree-2 vertex u, bordering F*
    for i in range(2, k):
        s.add(Or(g[i] == 6, g[i] == 50, g[i] == 51, g[i] == 3))

    # Edges 0 and 1 border F* (assume |F*| >= 6, so F* transfers 0 to f)
    s.add(g[0] == 6, g[1] == 6)
    add_collar_topology_constraints(s, g, k, defect_vertices={1})

    transfer = [0, 0] + [
        If(g[i] == 3, 60,
        If(g[i] == 51, 30,
        If(g[i] == 50, 20, 0)))
        for i in range(2, k)
    ]

    s.add(60 * (6 - k) + Sum(transfer) > 0)

    # Bitvector DP for cycle lengths around f
    dp = BitVecVal(1 << 2, BV_WIDTH)  # Edges 0 and 1 along f through u have length 2
    for i in range(2, k):
        step_base = dp << 1
        step_detour = If(g[i] == 3, dp << 2,
                      If(g[i] == 50, dp << 4,
                      If(g[i] == 51, (dp << 4) | (dp << 5),
                         BitVecVal(0, BV_WIDTH))))
        # Also if g[i-1] and g[i] share a spoke and one is 3 and one is 50/51,
        # routing around their union replaces 2 edges of f with (3+5-3) = 5 edges (shift << 5)
        dp = step_base | step_detour

    s.add((dp & BitVecVal(TARGET_MASK, BV_WIDTH)) == 0)

    res = s.check()
    if res == sat:
        m = s.model()
        pat = ["F*", "F*"] + [m.evaluate(g[j]).as_long() for j in range(2, k)]
        return f"SAT -> {pat}"
    return "UNSAT"


def check_F_star_v2(k_star: int, d_u_v: int, f_star_base_charge_offset: int = 10):
    """
    Tests F* with initial charge 60 * (f_star_base_charge_offset - k_star).
    Note: Standard merged charge is 10 - k_star, UNLESS u and v send part of their
    charge to f_u and f_v or F* only receives reduced charge across u, v!
    """
    if is_power_of_2_cycle(k_star):
        return "SKIP (2^m)"

    s = Solver()
    g = [Int(f"g_{i}") for i in range(k_star)]
    for i in range(k_star):
        s.add(Or(g[i] == 6, g[i] == 50, g[i] == 51, g[i] == 3))

    # u is at vertex 0 (between edge k_star-1 and 0)
    # v is at vertex d_u_v (between edge d_u_v-1 and d_u_v)
    add_collar_topology_constraints(s, g, k_star, defect_vertices={0, d_u_v})

    # Build transfers and BitVec DP simultaneously over the segments of F*
    dp = BitVecVal(1 << 0, BV_WIDTH)
    transfers = []

    u_prev = k_star - 1
    v_prev = d_u_v - 1

    i = 1
    while i < k_star - 1:
        if i == v_prev:
            # Across degree-2 vertex v: single face f_v spans edges v_prev and v_prev+1
            sz = g[v_prev]
            # A face f_v spanning 2 edges of F* is a SINGLE face in H (and G),
            # or we can set rule: F* receives 0 across its two defect vertices u, v!
            transfers.append(If(sz == 3, 60, If(sz == 51, 30, If(sz == 50, 20, 0))))
            dp = (dp << 2) | If(sz == 3, dp << 1,
                             If(sz == 50, dp << 3,
                             If(sz == 51, (dp << 3) | (dp << 4), BitVecVal(0, BV_WIDTH))))
            i += 2
        else:
            sz = g[i]
            transfers.append(If(sz == 3, 60, If(sz == 51, 30, If(sz == 50, 20, 0))))
            dp = (dp << 1) | If(sz == 3, dp << 2,
                             If(sz == 50, dp << 4,
                             If(sz == 51, (dp << 4) | (dp << 5), BitVecVal(0, BV_WIDTH))))
            i += 1

    # Finally handle degree-2 vertex u (spanning u_prev and 0)
    sz_u = g[0]
    transfers.append(If(sz_u == 3, 60, If(sz_u == 51, 30, If(sz_u == 50, 20, 0))))
    dp = (dp << 2) | If(sz_u == 3, dp << 1,
                     If(sz_u == 50, dp << 3,
                     If(sz_u == 51, (dp << 3) | (dp << 4), BitVecVal(0, BV_WIDTH))))

    s.add(60 * (f_star_base_charge_offset - k_star) + Sum(transfers) > 0)
    s.add((dp & BitVecVal(TARGET_MASK, BV_WIDTH)) == 0)

    res = s.check()
    if res == sat:
        m = s.model()
        pat = [m.evaluate(g[j]).as_long() for j in range(k_star)]
        return f"SAT -> {pat}"
    return "UNSAT"


if __name__ == "__main__":
    print("=== UPGRADED AUDIT 2: Ordinary Face f != F* touching u ===")
    for k in range(6, 22):
        print(f"|f|  = {k:2d} -> {check_ordinary_face_v2(k)}")

    print("\n=== UPGRADED AUDIT 1: Merged Face F* (with no-adj-triangles + exact 50/51) ===")
    for k_star in range(5, 22):
        for d in sorted(list({2, max(2, k_star // 2)})):
            if d <= k_star - 2:
                print(f"|F*| = {k_star:2d}, d(u,v) = {d:2d} -> {check_F_star_v2(k_star, d)}")
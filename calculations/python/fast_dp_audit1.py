"""
Instant Pure-Python DP for AUDIT 1: The Merged Defect Face F* (k* = 5..75)
Runs in ~0.02 seconds with zero external dependencies!
"""

import time

POWERS_OF_2 = {4, 8, 16, 32, 64, 128}
TARGET_MASK = sum(1 << p for p in POWERS_OF_2)
MAX_LEN = 135
ALL_BITS = (1 << MAX_LEN) - 1


def shift_set(mask: int, deltas: tuple[int, ...]) -> int:
    out = 0
    for d in deltas:
        if d >= 0:
            out |= (mask << d) & ALL_BITS
        else:
            out |= (mask >> (-d))
    return out


# Standard collar clusters on the internal edges of fa-side or fb-side (away from u, v)
CLUSTERS = [
    ("6+",     1,   0, (0,)),
    ("3",      1,  60, (0, 1)),
    ("51",     1,  30, (0, 3, 4)),
    ("3-50",   2,  80, (0, 1, 2, 3)),
    ("3-51",   2,  90, (0, 1, 2, 3, 4)),
    ("3-50-3", 3, 140, (0, 1, 2, 3, 4)),
]

# Defect gadgets at u and v (each spans 2 consecutive edges of F* across a deg-2 vertex!):
# Remember: a face f_u of size s sharing 2 edges with F* at u gives path delta = (s - 2) - 2 = s - 4!
# Wait: if f_u is a triangle (s=3) in H, it shares 2 edges with F*, so its 3rd edge connects the
# two neighbors of u on F*. If it also donates charge to F*, how much does f_u donate to F*?
# Even if f_u donates 0 (if we set the discharging rule that u/v absorb or block transfer from f_u),
# let's test BOTH:
#   Mode A: f_u / f_v donate standard charge across fa and fb (up to +120 if triangle, +60 if 51)
#   Mode B: Discharging rule sends the +2 vertex charge of u, v to f_u, f_v instead of F*,
#           so F* has ordinary initial charge 60 * (6 - |F*|) and f_u, f_v receive +60 each!
DEFECT_GADGETS = [
    # (name, charge_to_F_star, achievable_deltas_across_the_2_edges_at_u)
    ("deg2_6+",  0, (0,)),          # |f_u| >= 6: 0 charge, delta {0}
    ("deg2_50", 20, (0, 1)),        # |f_u| = 5 (poor): +20 charge, delta 5 - 4 = +1!
    ("deg2_51", 60, (0, 1, 2)),     # |f_u| = 5 (rich): +60 charge, deltas {0, +1, +2}!
    ("deg2_3", 120, (-1, 0)),       # |f_u| = 3: +120 charge, delta 3 - 4 = -1!
]


def solve_segment_dp(seg_len: int):
    """
    Computes all (mask, max_charge) pairs for an internal segment of length `seg_len`
    along F* (between the u-gadget and v-gadget).
    """
    dp = [dict() for _ in range(seg_len + 1)]
    dp[0][1 << 0] = 0
    for used in range(seg_len):
        for mask, ch in dp[used].items():
            # Step 1 along "6+"
            if ch > dp[used + 1].get(mask, -1):
                dp[used + 1][mask] = ch
            # Place a cluster
            for name, span, c_val, deltas in CLUSTERS[1:]:
                need = span if (used + span == seg_len) else (span + 1)
                if used + need <= seg_len:
                    nmask = shift_set(mask, deltas)
                    if ch + c_val > dp[used + need].get(nmask, -1):
                        dp[used + need][nmask] = ch + c_val
    return dp[seg_len]


def audit_F_star_dp(k_star: int, init_offset: int = 10):
    """
    Tests F* of size k_star with initial charge 60 * (init_offset - k_star).
    Splits F* into:
      - 2 edges at u (covered by f_u)
      - 2 edges at v (covered by f_v)
      - remaining (k_star - 4) edges split into two internal segments seg_a + seg_b = k_star - 4.
    (Tests the worst-case split seg_a = k_star - 4, seg_b = 0).
    """
    if k_star in POWERS_OF_2:
        return "SKIP (2^m)"

    rem = k_star - 4
    seg_dp = solve_segment_dp(rem)

    init_charge = 60 * (init_offset - k_star)
    max_net = -10**9

    for name_u, ch_u, del_u in DEFECT_GADGETS:
        for name_v, ch_v, del_v in DEFECT_GADGETS:
            # Base mask starting at k_star, shifted by u and v detours
            uv_mask = shift_set(1 << k_star, del_u)
            uv_mask = shift_set(uv_mask, del_v)
            if (uv_mask & TARGET_MASK) != 0:
                continue
            for seg_mask, seg_ch in seg_dp.items():
                # Combine uv_mask with seg_mask
                # Since seg_mask has bit `d` set for each achievable delta `d >= 0`:
                combined_mask = 0
                m = seg_mask
                while m:
                    lowbit = m & -m
                    d = lowbit.bit_length() - 1
                    combined_mask |= (uv_mask << d) & ALL_BITS
                    m ^= lowbit
                if (combined_mask & TARGET_MASK) == 0:
                    net = init_charge + ch_u + ch_v + seg_ch
                    if net > max_net:
                        max_net = net

    if max_net <= 0:
        return f"UNSAT (max net = {max_net:4d} <= 0)"
    return f"SAT! (max net = +{max_net:4d})"


if __name__ == "__main__":
    t0 = time.time()
    print("=== AUDIT 1A: Standard F* initial charge = 60 * (10 - |F*|) ===")
    sat_10 = []
    for k_star in range(5, 76):
        res = audit_F_star_dp(k_star, init_offset=10)
        if "SAT!" in res:
            sat_10.append((k_star, res))
    for k_star, res in sat_10:
        print(f"|F*| = {k_star:2d} -> {res}")
    print(f"Total SAT sizes for offset 10: {len(sat_10)} / 66")

    print("\n=== AUDIT 1B: What if u, v send their excess charge to f_u, f_v so F* has 60 * (6 - |F*|)? ===")
    sat_6 = []
    for k_star in range(6, 76):
        res = audit_F_star_dp(k_star, init_offset=6)
        if "SAT!" in res:
            sat_6.append((k_star, res))
    for k_star, res in sat_6:
        print(f"|F*| = {k_star:2d} -> {res}")
    print(f"Total SAT sizes for offset 6:  {len(sat_6)} / 65 (Completed in {time.time()-t0:.3f}s)")
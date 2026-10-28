"""
Instant Pure-Python Bitmask DP Audit (Runs k = 6..71 in ~0.01 seconds!)
=======================================================================
Why Z3 was slow: Z3 branched on 4^k ordered sequences of gadgets.
Why this is instant: At step i along the collar of a k-gon, the state only
depends on:
  - `prev_g`: the gadget type at i-1 (4 choices)
  - `mask`  : the 129-bit achievable cycle-length bitmask

Wait: even better! Instead of tracking all 2^129 masks, each independent
collar gadget (or coupled cluster like `3`, `50-3`, `3-50-3`, `51`, etc.)
has a fixed (charge_contribution, length_offset_mask, base_edges_used) tuple!
"""

import time

POWERS_OF_2 = {4, 8, 16, 32, 64, 128}
TARGET_MASK = sum(1 << p for p in POWERS_OF_2)
MAX_LEN = 129
ALL_BITS = (1 << MAX_LEN) - 1


def shift_set(mask: int, deltas: tuple[int, ...]) -> int:
    out = 0
    for d in deltas:
        if d >= 0:
            out |= (mask << d) & ALL_BITS
        else:
            out |= (mask >> (-d))
    return out


# =====================================================================
# Catalogue of Irreducible Collar Clusters (separated by >=6-faces)
# Each cluster spans `span` consecutive edges of f, donates `charge` (scaled by 60),
# and replaces those `span` edges with a set of achievable path lengths `lengths`.
# =====================================================================
# Wait: along `span` edges of f, taking the base path along f uses `span` edges (delta = 0).
# Detouring through the cluster adds `delta` edges to the base `span`:
CLUSTERS = [
    # (name, span_on_f, charge_to_f, achievable_deltas_from_base_span)
    ("6+",       1,   0, (0,)),               # Face of size >= 6: 0 charge, delta {0}
    ("3",        1,  60, (0, 1)),             # Isolated triangle: +60 charge, delta {0, +1}
    ("51",       1,  30, (0, 3, 4)),          # 5-gon + outer 3-gon: +30 charge, delta {0, +3, +4}
    ("3-50",     2,  80, (0, 1, 2, 3)),       # 3-gon + 5-gon sharing spoke: +80 charge, deltas {0,1,2,3}
    ("3-51",     2,  90, (0, 1, 2, 3, 4)),    # 3-gon + (5-gon w/ outer 3-gon): +90, deltas {0,1,2,3,4}
    ("3-50-3",   3, 140, (0, 1, 2, 3, 4)),    # Two 3-gons flanking a 5-gon: +140, deltas {0,1,2,3,4}
]


def audit_ordinary_face_dp(k: int):
    """
    Finds the MAXIMUM possible final charge of an ordinary face f != F* of size k
    (touching degree-2 vertex u on 2 consecutive edges bordering F*) among all
    collar configurations that AVOID hitting any 2^m-cycle (4, 8, 16, 32, 64, 128).
    """
    if k in POWERS_OF_2:
        return "SKIP (2^m)"

    # Edges 0 and 1 border F* across degree-2 vertex u (span = 2, base length = 2, charge = 0)
    # We fill the remaining (k - 2) edges of f using clusters separated by "6+" edges.
    rem = k - 2

    # dp[used_edges] = dict mapping `achievable_delta_mask` -> max_charge_transfer
    # To prevent two clusters from touching without a "6+" separator, every cluster
    # of charge > 0 (except at the very end) consumes `span + 1` edges (including a trailing "6+").
    dp = [dict() for _ in range(rem + 1)]
    dp[0][1 << 0] = 0  # 0 edges used, delta = {0}, charge = 0

    for used in range(rem):
        for mask, ch in dp[used].items():
            # Option 1: Step 1 edge along a >=6 face ("6+")
            m_next = dp[used + 1].get(mask, -1)
            if ch > m_next:
                dp[used + 1][mask] = ch

            # Option 2: Place a positive-charge cluster followed by a "6+" separator (if not at end)
            for name, span, c_val, deltas in CLUSTERS[1:]:
                need = span if (used + span == rem) else (span + 1)
                if used + need <= rem:
                    new_mask = shift_set(mask, deltas)
                    # Shift the mask by base `k` to check if it hits a 2^m-cycle right away:
                    # (We can prune any mask that ALREADY hits a 2^m-cycle!)
                    if ((new_mask << k) & TARGET_MASK) != 0:
                        continue
                    prev_best = dp[used + need].get(new_mask, -1)
                    if ch + c_val > prev_best:
                        dp[used + need][new_mask] = ch + c_val

    init_charge = 60 * (6 - k)
    max_net = -10**9
    best_mask = 0
    for mask, ch in dp[rem].items():
        if ((mask << k) & TARGET_MASK) == 0:
            if init_charge + ch > max_net:
                max_net = init_charge + ch
                best_mask = mask

    if max_net <= 0:
        return f"UNSAT (max net charge = {max_net:4d} <= 0)"
    else:
        deltas_hit = [d for d in range(60) if (best_mask >> d) & 1]
        cycles_hit = [k + d for d in deltas_hit]
        return f"SAT! (max net charge = +{max_net}, cycles = {cycles_hit})"


if __name__ == "__main__":
    t0 = time.time()
    print("=== INSTANT PURE-PYTHON DP AUDIT (k = 6..71) ===")
    for k in range(6, 72):
        res = audit_ordinary_face_dp(k)
        if "SAT!" in res or k <= 25 or k >= 68:
            print(f"|f| = {k:2d} -> {res}")
    print(f"\nCompleted k = 6..71 in {time.time() - t0:.4f} seconds!")
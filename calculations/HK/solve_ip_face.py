"""
solve_ip_face.py - Exact Integer Program / Bounded Knapsack Solver
for elimination of face sizes k >= 14 in cubic planar graphs.
Zero external dependencies (pure Python standard library).
"""

from collections import defaultdict

# Cluster Catalog: (Name, Perimeter |P|, Charge ch_f, Extension M)
CLUSTERS = [
    ("Neutral",     1,  0.0,       0),
    ("Tri_iso",     1,  1.0 / 3.0, 1),
    ("Tri_5",       2,  2.0 / 3.0, 1),
    ("5_tri_5",     3,  1.0,       1),
    ("Tri_9_tri",   4,  2.0,       2),
    ("Dense_18",   18, 17.0,       3),
]

def solve_face_size(k):
    # Determine the next forbidden power-of-two cycle length
    power_of_2 = 1 << (k.bit_length())
    gap = power_of_2 - k
    max_extension = gap - 1

    # Exact DP knapsack: dp[(perimeter_used, extension_used)] = (best_charge, counts_tuple)
    dp = {(0, 0): (0.0, (0,) * len(CLUSTERS))}

    for c_idx, (name, p_len, chg, ext) in enumerate(CLUSTERS):
        next_dp = dict(dp)
        for (p, m), (cur_chg, counts) in dp.items():
            step = 1
            while True:
                np_ = p + step * p_len
                nm_ = m + step * ext
                if np_ > k or nm_ > max_extension:
                    break
                nchg = cur_chg + step * chg
                new_counts = list(counts)
                new_counts[c_idx] += step
                new_counts = tuple(new_counts)

                if (np_, nm_) not in next_dp or nchg > next_dp[(np_, nm_)][0]:
                    next_dp[(np_, nm_)] = (nchg, new_counts)
                step += 1
        dp = next_dp

    best_charge = -1.0
    best_counts = None
    for (p, m), (chg, counts) in dp.items():
        if p == k and m <= max_extension:
            if chg > best_charge:
                best_charge = chg
                best_counts = counts

    if best_charge < 0:
        return None, None, False

    initial_charge = 4 - k
    final_charge = initial_charge + best_charge
    solution = {CLUSTERS[i][0]: best_counts[i] for i in range(len(CLUSTERS)) if best_counts[i] > 0}
    return final_charge, solution, True

def main():
    print("=" * 72)
    print("  EXACT INTEGER PROGRAM AUDIT FOR LARGE FACES (k >= 14)")
    print("=" * 72)
    print(f"{'Size k':<8}{'Next 2^m':<10}{'Max Influx':<14}{'Base Chg':<10}{'Max ch*(f)':<14}{'Status'}")
    print("-" * 72)

    for k in range(14, 72):
        if k in [16, 32, 64]:
            continue  # Dyadic lengths forbidden by hypothesis

        final_chg, sol, ok = solve_face_size(k)
        if not ok:
            print(f"{k:<8} INFEASIBLE (perimeter cannot be closed within extension gap)")
            continue

        power_of_2 = 1 << (k.bit_length())
        base_chg = 4 - k
        max_influx = final_chg - base_chg
        status = "ELIMINATED" if final_chg <= 1e-5 else "SURVIVES"

        print(f"{k:<8}{power_of_2:<10}{max_influx:<14.3f}{base_chg:<10}{final_chg:<14.3f}{status}")

    print("=" * 72)

if __name__ == "__main__":
    main()
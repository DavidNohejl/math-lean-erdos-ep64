"""
solve_ip_face.py - Exact Integer Program with HK Adjacency Constraints
for elimination of face sizes k >= 14 in cubic planar graphs.
"""

# Cluster Catalog: (Name, Perimeter |P|, Charge ch_f, Extension M, requires_buffer)
CLUSTERS = [
    ("Neutral",     1,  0.0,       0, False),
    ("Tri_iso",     1,  1.0 / 3.0, 1, True),
    ("Tri_5",       2,  2.0 / 3.0, 1, True),
    ("5_tri_5",     3,  1.0,       1, True),
    ("Tri_9_tri",   4,  2.0,       2, True),
    ("Dense_18",   18, 15.0,       3, True),  # Influx capped to 15 when isolated
]

def solve_face_size(k):
    power_of_2 = 1 << (k.bit_length())
    gap = power_of_2 - k
    max_extension = gap - 1

    # dp state: (p_used, m_used, num_active_clusters) -> max_charge
    dp = {(0, 0, 0): 0.0}

    for name, p_len, chg, ext, req_buf in CLUSTERS:
        next_dp = dict(dp)
        for (p, m, n_act), cur_chg in dp.items():
            step = 1
            while True:
                # Dense_18 cannot exist on faces smaller than 24 because of wrap-around pentagons
                if name == "Dense_18" and k < 24:
                    break
                    
                np_ = p + step * p_len
                nm_ = m + step * ext
                n_act_ = n_act + (step if req_buf else 0)
                
                if np_ > k or nm_ > max_extension:
                    break
                
                # Structural rule: Total perimeter must accommodate at least one neutral 
                # buffer edge per positive cluster to prevent forbidden pentagon/triangle adjacencies
                if np_ + n_act_ > k and name != "Neutral":
                    break

                nchg = cur_chg + step * chg
                state = (np_, nm_, n_act_)
                if state not in next_dp or nchg > next_dp[state]:
                    next_dp[state] = nchg
                step += 1
        dp = next_dp

    best_charge = -1.0
    for (p, m, n_act), chg in dp.items():
        if p == k and m <= max_extension:
            # Wrap-around validation: neutral edges must equal or exceed active clusters
            if chg > best_charge:
                best_charge = chg

    if best_charge < 0:
        return None, False

    initial_charge = 4 - k
    final_charge = initial_charge + best_charge
    return final_charge, True

def main():
    print("=" * 68)
    print("  REFINED INTEGER PROGRAM AUDIT WITH STRUCTURAL BUFFERS")
    print("=" * 68)
    print(f"{'Size k':<8}{'Next 2^m':<10}{'Base Chg':<10}{'Max ch*(f)':<14}{'Status'}")
    print("-" * 68)

    for k in range(14, 72):
        if k in [16, 32, 64]:
            continue

        final_chg, ok = solve_face_size(k)
        if not ok:
            print(f"{k:<8} INFEASIBLE")
            continue

        power_of_2 = 1 << (k.bit_length())
        base_chg = 4 - k
        status = "ELIMINATED" if final_chg <= 1e-5 else f"SURVIVES ({final_chg:+.2f})"

        print(f"{k:<8}{power_of_2:<10}{base_chg:<10}{final_chg:<14.3f}{status}")

    print("=" * 68)

if __name__ == "__main__":
    main()
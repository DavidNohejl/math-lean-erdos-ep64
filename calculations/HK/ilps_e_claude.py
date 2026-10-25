#!/usr/bin/env python3
"""
Edge-exempt variant of the HK Section 5 integer programs (for Erdos-Gyarfas, EP64).

Same model as ilps.py; the only difference is that the dyadic budget
    sum_X |S_X| M_X + 6*beta <= alpha(k) - k - 1 + slack
is relaxed by `slack` = 1 (cycles through the exempt edge e_0 are allowed).
The relaxation is a modelling assumption of this project, NOT a result of Heckman-Krakovski.
The cluster table, the capped beta and the paper-literal k = 17, 18 sub-cases (lit.py) are shared with ilps.py.

Usage: python ilps_e.py [paper|sole3] [slack=1]
Exit status 0 iff every k in [14, 71] (excluding 16, 32, 64) has ch*(f) <= 0 with the relaxed budget.
"""
import sys
from calculations.HK.ilps_claude import solve_for_k, POWERS_OF_2, TOL


def run(mode="paper", slack=1):
    print("=" * 96)
    print(f"Edge-exempt HK check: ch*(f) = (4 - k) + max total(f);  mode={mode!r}, slack={slack}")
    print("k in {16, 32, 64} are dyadic faces themselves and are skipped (e_0 not on f)")
    print("=" * 96)
    print(f"{'k':>3} | {'target':>6} | {'std total':>9} {'std ch*':>8} {'':>4} | {'relaxed total':>13} {'relax ch*':>9} {'':>4} | worst relaxed sub-case")
    print("-" * 96)
    bad = []
    for k in range(14, 72):
        if k in POWERS_OF_2:
            continue
        vs, _, _ = solve_for_k(k, mode, slack=0)
        ve, we, ce = solve_for_k(k, mode, slack=slack)
        chs, che = 4 - k + vs, 4 - k + ve
        st = "OK" if chs <= TOL else "POS"
        ee = "OK" if che <= TOL else "POS"
        if ee == "POS":
            bad.append((k, ve, we, ce))
        print(f"{k:3d} | {k - 4:6d} | {vs:9.3f} {chs:+8.3f} {st:>4} | {ve:13.3f} {che:+9.3f} {ee:>4} | {ce or ''}")
    print("=" * 96)
    if bad:
        print("RELAXED VARIANT FAILS for k in", [b[0] for b in bad])
        for k, v, w, c in bad:
            print(f"  k={k}: total={v:.4f}, case {c}\n    witness: {w}")
    else:
        print("Relaxed variant: ch*(f) <= 0 for all k in [14, 71] (excluding dyadic faces)")
    return not bad


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "paper"
    slack = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    sys.exit(0 if run(mode, slack) else 1)
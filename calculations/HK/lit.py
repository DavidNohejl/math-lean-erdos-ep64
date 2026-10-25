#!/usr/bin/env python3
"""
Paper-literal sub-case table for |f| in {17, 18} (HK Section 5, eqs. (24)-(58)).

subcases(mode) -> {case name: [(coeff dict, lo, hi), ...]}   (lo/hi None = unbounded)

mode = "paper"  : exactly the equations the paper lists, nothing more.
mode = "sole3"  : additionally zero every other S_F cluster in cases 2.1.1, 2.2.1, 2.2.2.1,
                  using the paper's remark that every 3-face adjacent to f already lies in
                  F(c_1) u F(c_2) (otherwise a 32-cycle).  This is plausible but not an equation
                  of the paper; it is what the older ilps.py / ilps_e.py did.

Run `python lit.py [paper|sole3]` for a per-sub-case table with witnesses for k = 17, 18.
"""

import sys
from calculations.HK.ilps_claude import solve_ip, SF_NAMES, TOL

S3 = ["(3)^3/2", "(3)^7/5", "(3)^4/3"]          # all of S_(3)
S35 = ["(3,5)^8/3", "(3,5)^7/3"]                 # all of S_(3,5)
NINE_ZERO = ["(3,9,3,5^3)", "(5,3,9,3,5^3)", "(5^3,3,9,3,5^3)"]   # eqs (34), (36)


def zero(names):
    return ({n: 1 for n in names}, 0, 0)


def bound(names, lo, hi):
    return ({n: 1 for n in names}, lo, hi)


def subcases(mode="paper"):
    sole = mode == "sole3"
    cases = {}

    # Case 1: (24) |S_(3)^{3/2}| + |S_(3,5)^{8/3}| = 0
    c24 = zero(["(3)^3/2", "(3,5)^8/3"])
    cases["1.1  (24),(25)"] = [c24, bound(["(6,3,6)"], 0, 1)]
    cases["1.2  (24),(26),(27)"] = [c24, bound(["(6,3,6)"], 2, None), zero(["(3)^7/5"])]

    # Case 2.1: (29) |S_(3,5)^{8/3}| = 0
    c29 = zero(["(3,5)^8/3"])

    # 2.1.1: (31) 3 <= |S_(3)^{3/2}| <= 4, (32) (3,5^3),(6,3,6),(6,3,6,5) = 0, (33) (3)^{7/5} = 0, (34)
    c211 = [c29, bound(["(3)^3/2"], 3, 4),
            zero(["(3,5^3)", "(6,3,6)", "(6,3,6,5)"]), zero(["(3)^7/5"]), zero(NINE_ZERO)]
    if sole:
        c211.append(zero([n for n in SF_NAMES if n != "(3)^3/2"]))
    cases["2.1.1  (29),(31)-(34)"] = c211

    # 2.1.2: (35) 1 <= |S_(3)^{3/2}| <= 2, (36)
    c35 = bound(["(3)^3/2"], 1, 2)
    base212 = [c29, c35, zero(NINE_ZERO)]
    cases["2.1.2.1  (37)"] = base212 + [zero(["(3,5^3)", "(3,5,6,3)", "(6,3,6)"])]
    # (39): the three clusters (3,5^3),(3,5,6,3),(6,3,6) sum to exactly 1
    c39 = bound(["(3,5^3)", "(3,5,6,3)", "(6,3,6)"], 1, 1)
    cases["2.1.2.2(i)  (39),(40)"] = base212 + [c39, bound(["(6,3,6)"], 1, 1)]
    cases["2.1.2.2(ii) (39),(41),(42)"] = base212 + [
        c39, bound(["(3,5,6,3)"], 1, 1), bound(["(3)^7/5"] + S35, None, 2)]
    cases["2.1.2.2(iii) (39),(43),(44)"] = base212 + [
        c39, bound(["(3,5^3)"], 1, 1), bound(["(3)^7/5"] + S35, None, 3)]

    # 2.2.1: (47) |S_(3,5)^{8/3}| = 2, (48)
    c221 = [bound(["(3,5)^8/3"], 2, 2),
            zero(S3 + ["(6,3,6)", "(3,5,6,3)", "(3,5^3)"] + NINE_ZERO)]
    if sole:
        c221.append(zero([n for n in SF_NAMES if n != "(3,5)^8/3"]))
    cases["2.2.1  (47),(48)"] = c221

    # 2.2.2.1: (49) |S_(3,5)^{8/3}| = 1, (51) 1 <= |S_(3)^{3/2}| <= 2, (52)
    c49 = bound(["(3,5)^8/3"], 1, 1)
    c2221 = [c49, bound(["(3)^3/2"], 1, 2),
             zero(["(6,3,6,5,3)", "(3)^7/5", "(3)^4/3", "(6,3,6)", "(3,5,6,3)", "(3,5^3)"] + NINE_ZERO)]
    if sole:
        c2221.append(zero([n for n in SF_NAMES if n not in ("(3,5)^8/3", "(3)^3/2")]))
    cases["2.2.2.1  (49),(51),(52)"] = c2221

    # 2.2.2.2: (53) |S_(3)^{3/2}| = 0, (54), (55)
    c53 = zero(["(3)^3/2"])
    c54z = zero(["(5^3,3,9,3,5^3)", "(5,3,9,3,5^3)"])
    c54 = bound(["(6,3,6,6,3)", "(3,5,6,3)", "(6,3,6)", "(3,5^3)"], None, 1)
    c55 = [bound(["(6,3,6,5)"] + S35, None, 1), bound(["(6,3,6,5,3)"] + S35, None, 1)]
    cases["2.2.2.2(a)  (53)-(56)"] = [c49, c53, c54z, c54, *c55, zero(["(3,5^3)"])]
    cases["2.2.2.2(b)  (53)-(55),(57),(58)"] = [c49, c53, c54z, c54, *c55,
                                               bound(["(3,5^3)"], 1, 1), bound(S3, None, 3)]
    return cases


def main(mode="paper"):
    ok = True
    for k in (17, 18):
        print(f"\nk = {k}   target total(f) <= {k - 4}   (mode={mode})")
        print(f"  {'sub-case':32s} {'max total':>9s}   status")
        for name, extra in subcases(mode).items():
            v, w = solve_ip(k, extra, use_F=True)
            flag = "OK" if v <= k - 4 + TOL else "POS"
            ok &= flag == "OK"
            print(f"  {name:32s} {v:9.3f}   {flag}")
            if flag == "POS":
                print(f"      witness: {w}")
    print("\nALL OK" if ok else "\nSome sub-cases exceed k-4: the paper's IP argument does not close them.")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1] if len(sys.argv) > 1 else "paper") else 1)
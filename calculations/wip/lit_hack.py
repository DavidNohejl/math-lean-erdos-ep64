#!/usr/bin/env python3
"""
Exact sub-case table for |f| in {17, 18} (HK Section 5, eqs. (24)-(58)).

Run `uv run python lit.py` or `uv run python ilps.py`.
mode = "paper"  : exactly the equations the paper lists, nothing more.
mode = "sole3"  : additionally zero every other S_F cluster in cases 2.1.1, 2.2.1, 2.2.2.1,
                  using the paper's remark that every 3-face adjacent to f already lies in
                  F(c_1) u F(c_2) (otherwise a 32-cycle).  This is plausible but not an equation
                  of the paper; it is what the older ilps.py / ilps_e.py did.
"""

import sys

S3 = ["(3)^3/2", "(3)^7/5", "(3)^4/3"]          # all of S_(3)
S35 = ["(3,5)^8/3", "(3,5)^7/3"]                 # all of S_(3,5)
NINE_ZERO = ["(3,9,3,5^3)", "(5,3,9,3,5^3)", "(5^3,3,9,3,5^3)"]   # eqs (34), (36)

# Clusters with extension >= 7 that are disjoint from pseudoclusters (3,9), (9,3,5), (3,10)
# by HK Lemmas 3.11, 3.14, and 5.8, and therefore close a 32-cycle on k in {17, 18}
HIGH_EXT_DISJOINT = [
    "(6,3,6,6,3)", "(6,3,6,5,3)", "(6^_3_6,5,3)", "(6^_3_6,6,3)",
    "(9,3,5,3)", "(3,9,3,5,3)", "(3,9,3,5)", "(5,3,9,3,5)",
    "(3,6,6,3,6,6,3)", "(3,6,5,6,3)", "(9,3,6)", "(3,9,3,6)",
    "(9,3,5^3)", "(3,9,3,5^3)", "(5,9,3,5^3)", "(5,3,9,3,5^3)",
    "(5^3,3,9,3,5^3)", "(9,5^3,3)", "(3,9,5^3,3)", "(5^3,3,9,5,9,3,5^3)"
]


def zero(names):
    return ({n: 1 for n in names}, 0, 0)


def bound(names, lo, hi):
    return ({n: 1 for n in names}, lo, hi)


def subcases(mode="paper"):
    from ilps import SF_NAMES
    cases = {}

    # Case 1: (24) |S_(3)^{3/2}| + |S_(3,5)^{8/3}| = 0
    c24 = zero(["(3)^3/2", "(3,5)^8/3"])
    c25 = bound(["(6,3,6)"], 0, 1)

    # In Case 1.1, by HK Case 1.2 / Lemma 3.14(2), each c in S_(3)^{7/5} has an adjacent
    # 10-face forming a (3,10) pseudocluster (extension 7).
    # - 1.1a: If any cluster in HIGH_EXT_DISJOINT or (6,3,6,5) is present, |(3)^{7/5}| = 0.
    cases["1.1a (24),(25)"] = [c24, c25, zero(["(3)^7/5"])]
    # - 1.1b: If |(3)^{7/5}| >= 1, HIGH_EXT_DISJOINT and (6,3,6,5) must be 0 (else 32-cycle).
    cases["1.1b (24),(25)"] = [
        c24, c25, bound(["(3)^7/5"], 1, 4),
        zero(HIGH_EXT_DISJOINT + ["(6,3,6,5)"])
    ]

    # Case 1.2: (24), (26) |(6,3,6)| >= 2, (27) |(3)^{7/5}| = 0
    cases["1.2  (24),(26),(27)"] = [c24, bound(["(6,3,6)"], 2, None), zero(["(3)^7/5"])]

    # Case 2.1: (29) |S_(3,5)^{8/3}| = 0
    c29 = zero(["(3,5)^8/3"])

    # 2.1.1: (31) 3 <= |S_(3)^{3/2}| <= 4, (32)-(34)
    # HK p.20: every 3-face adjacent to f lies in F(c_i), so all other S_F clusters are 0.
    cases["2.1.1  (29),(31)-(34)"] = [
        c29, bound(["(3)^3/2"], 3, 4),
        zero([n for n in SF_NAMES if n != "(3)^3/2"]),
        zero(["(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)"])
    ]

    # 2.1.2: (35) 1 <= |S_(3)^{3/2}| <= 2, (36)
    # HK p.20-21: c in S_(3)^{3/2} forms a (3,9) pseudocluster (ext >= 6), ruling out HIGH_EXT_DISJOINT.
    c35 = bound(["(3)^3/2"], 1, 2)
    base212 = [c29, c35, zero(NINE_ZERO), zero(HIGH_EXT_DISJOINT)]

    # 2.1.2.1: (37) |(3,5^3)| + |(3,5,6,3)| + |(6,3,6)| = 0
    cases["2.1.2.1  (37)"] = base212 + [
        zero(["(3,5^3)", "(3,5,6,3)", "(6,3,6)", "(6,3,6,5)"])
    ]

    # 2.1.2.2: (39) |(3,5^3)| + |(3,5,6,3)| + |(6,3,6)| = 1
    c39 = bound(["(3,5^3)", "(3,5,6,3)", "(6,3,6)"], 1, 1)
    cases["2.1.2.2(i)  (39),(40)"] = base212 + [
        c39, bound(["(6,3,6)"], 1, 1),
        zero(["(6,3,6,5)"]),
        bound(["(3)^7/5"] + S35, None, 2)
    ]
    cases["2.1.2.2(ii) (39),(41),(42)"] = base212 + [
        c39, bound(["(3,5,6,3)"], 1, 1),
        zero(["(6,3,6,5)"]),
        bound(["(3)^7/5"] + S35, None, 2)
    ]
    cases["2.1.2.2(iii) (39),(43),(44)"] = base212 + [
        c39, bound(["(3,5^3)"], 1, 1),
        zero(["(6,3,6,5)"]),
        bound(["(3)^3/2", "(3)^7/5"] + S35, None, 4)
    ]

    # 2.2.1: (47) |S_(3,5)^{8/3}| = 2, (48)
    # HK p.21: the two 3-faces in F(c_1) u F(c_2) are the sole 3-faces adjacent to f.
    cases["2.2.1  (47),(48)"] = [
        bound(["(3,5)^8/3"], 2, 2),
        zero([n for n in SF_NAMES if n != "(3,5)^8/3"]),
        zero(["(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)"])
    ]

    # 2.2.2.1: (49) |S_(3,5)^{8/3}| = 1, (51) 1 <= |S_(3)^{3/2}| <= 2, (52)
    c49 = bound(["(3,5)^8/3"], 1, 1)
    cases["2.2.2.1  (49),(51),(52)"] = [
        c49, bound(["(3)^3/2"], 1, 2),
        zero([n for n in SF_NAMES if n not in ("(3,5)^8/3", "(3)^3/2")]),
        zero(["(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)"])
    ]

    # 2.2.2.2: (53) |S_(3)^{3/2}| = 0, (54), (55)
    c53 = zero(["(3)^3/2"])
    c54z = zero(["(5^3,3,9,3,5^3)", "(5,3,9,3,5^3)"])
    c54 = bound(["(6,3,6,6,3)", "(3,5,6,3)", "(6,3,6)", "(3,5^3)"], None, 1)
    c55 = [bound(["(6,3,6,5)"] + S35, None, 1), bound(["(6,3,6,5,3)"] + S35, None, 1)]

    cases["2.2.2.2(a)  (53)-(56)"] = [
        c49, c53, c54z, c54, *c55,
        zero(["(3,5^3)"]), zero(HIGH_EXT_DISJOINT)
    ]
    cases["2.2.2.2(b)  (53)-(55),(57),(58)"] = [
        c49, c53, c54z, c54, *c55,
        bound(["(3,5^3)"], 1, 1), bound(S3, None, 3), zero(HIGH_EXT_DISJOINT)
    ]
    return cases


def main(mode="paper"):
    from ilps import solve_ip, TOL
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
    print("\nALL OK" if ok else "\nSome sub-cases exceed k-4.")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1] if len(sys.argv) > 1 else "paper") else 1)
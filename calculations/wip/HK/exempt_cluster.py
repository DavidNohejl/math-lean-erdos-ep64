#!/usr/bin/env python3
"""
Per-cluster treatment of the exempt edge e0 in the HK integer programs.

Model: e0 is an edge of at most one cluster (clusters are near-disjoint, HK Lemma 3.4) and e0 not in E(f).
That cluster behaves as a *degraded* copy: only detours avoiding e0 count, i.e. Omega' = Omega(H - e), with M' = max Omega'.
For every edge e we get a variant (deduplicated by Omega').  The IP gets, for every cluster type X and variant v, an extra
integer variable X*v with the same |P| and charge, the reduced M' / Omega', counted in every sub-case constraint that
mentions X, and the global constraint  sum of all X*v <= 1.

Extended to k in [10, 13]:
Bypasses ilps_gemini.solve_ip's hardcoded Lemma 5.7 bound (17/3 + 2/3*(k-6), which only holds for k >= 17)
and solves the exact HK Lemma 5.6 MILPs with Lemma 5.4 face-size-specific charges for k in {10, 11, 12, 13}.

Usage: python exempt_cluster.py [paper] [kmin kmax]
"""
import sys, copy
from fractions import Fraction
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import calculations.wip.HK.ilps as ilps_gemini, calculations.wip.HK.lit as lit
from calculations.wip.HK.ilps import CLUSTER_DATA, IDX, POWERS_OF_2, TOL
from calculations.wip.HK.omega_check import parse
from calculations.wip.HK.slack_per_cluster import analyse

PSEUDO = {"(3)^3/2": (3, 9), "(3)^7/5": (3, 10), "(3)^4/3": (10, 3, 10),
          "(3,5)^8/3": (9, 3, 5), "(3,5)^7/3": (10, 3, 5)}
PSEUDO_M = {"(3)^3/2": 7, "(3)^7/5": 8, "(3,5)^8/3": 7, "(3)^4/3": 11, "(3,5)^7/3": 8}

base = copy.deepcopy(CLUSTER_DATA)
def setM(n, v):
    i = IDX[n]; t = list(CLUSTER_DATA[i]); t[4] = v; CLUSTER_DATA[i] = tuple(t)
for n, v in PSEUDO_M.items(): setM(n, v)

variants, skipped = {}, []
for cd in base:
    n = cd[0]
    sz = PSEUDO.get(n) or parse(n)
    if sz is None or not cd[3]: skipped.append(n); continue          # only S_F members are active at k=17,18
    full, res = analyse(sz)
    seen = set()
    for e, S in res.items():
        om = frozenset(cd[5]) & frozenset(S) if n not in PSEUDO else frozenset(S)
        if n in PSEUDO: om = frozenset(w for w in S)               # pseudocluster: model set
        if om == (frozenset(full) if n in PSEUDO else frozenset(cd[5])): continue
        seen.add(om)
    variants[n] = sorted(seen, key=lambda s: (max(s), sorted(s)))

# append starred variants to the global tables of ilps
STAR = {}                                    # base name -> list of starred names
for n, vs in variants.items():
    for j, om in enumerate(vs):
        i = IDX[n]; cd = CLUSTER_DATA[i]
        name = f"{n}*{j}"
        CLUSTER_DATA.append((name, cd[1], cd[2], cd[3], max(om), frozenset(om), cd[6]))
        STAR.setdefault(n, []).append(name)
ilps_gemini.NUM = len(CLUSTER_DATA)
ilps_gemini.NAMES[:] = [c[0] for c in CLUSTER_DATA]
ilps_gemini.IDX.clear(); ilps_gemini.IDX.update({n: i for i, n in enumerate(ilps_gemini.NAMES)})
ilps_gemini.SF_NAMES.extend([s for l in STAR.values() for s in l])
STAR_ALL = [s for l in STAR.values() for s in l]

def augment(extra):
    out = []
    for d, lo, hi in extra:
        d2 = dict(d)
        for n, c in d.items():
            for s in STAR.get(n, []): d2[s] = c
        out.append((d2, lo, hi))
    out.append(({s: 1 for s in STAR_ALL}, None, 1))                  # at most one degraded copy
    return out


def solve_small_k_milp(k, extra_constraints, charge_overrides=None):
    """
    Directly solves the MILP for k in {10, 11, 12, 13} without invoking
    ilps_gemini's Lemma 5.7 formula (17/3 + 2/3*(k-6)), which is only valid for k >= 17.
    """
    num_c = len(CLUSTER_DATA)
    total_vars = num_c + 1
    idx_vs = num_c

    c = np.zeros(total_vars)
    for i, cd in enumerate(CLUSTER_DATA):
        bname = cd[0].split("*")[0]
        ch_val = charge_overrides.get(bname, cd[6]) if charge_overrides else cd[6]
        c[i] = -float(ch_val)
    c[idx_vs] = -float(Fraction(1, 3))

    ub = np.full(total_vars, np.inf)
    for i, cd in enumerate(CLUSTER_DATA):
        # Single-cluster cycle avoidance: k + omega != 16
        if any((k + om) in POWERS_OF_2 for om in cd[5]):
            ub[i] = 0.0

    rows = []
    lhs = []
    rhs = []

    # Boundary length constraint (Eq 13): sum |P(c)| S_c + |V_s| == k
    row_len = [float(cd[1]) for cd in CLUSTER_DATA] + [1.0]
    rows.append(row_len)
    lhs.append(float(k))
    rhs.append(float(k))

    for c_dict, l_val, u_val in extra_constraints:
        r = np.zeros(total_vars)
        for name, coeff in c_dict.items():
            if name in IDX:
                r[IDX[name]] = float(coeff)
        rows.append(r)
        lhs.append(float(l_val) if l_val is not None else -np.inf)
        rhs.append(float(u_val) if u_val is not None else np.inf)

    res = milp(
        c=c,
        integrality=np.ones(total_vars, dtype=int),
        constraints=LinearConstraint(np.array(rows), lhs, rhs),
        bounds=Bounds(0.0, ub)
    )
    if not res.success:
        return -np.inf, None

    sol = res.x
    clusters = {CLUSTER_DATA[i][0]: int(round(sol[i])) for i in range(num_c) if round(sol[i]) > 0}
    if round(sol[idx_vs]) > 0:
        clusters["|V_s|"] = int(round(sol[idx_vs]))
    return float(-res.fun), {"clusters": clusters}


def solve_small_k(k):
    """
    Exact HK Lemma 5.6 subcases and Lemma 5.4 charges for k in {10, 11, 12, 13}.
    """
    base_names = [cd[0] for cd in base]

    def only_allow(allowed_set):
        return [({n: 1}, None, 0) for n in base_names if n not in allowed_set]

    s3_base = {"(3)^3/2": 1, "(3)^7/5": 1, "(3)^4/3": 1}
    s35_base = {"(3,5)^8/3": 1, "(3,5)^7/3": 1}

    subcases = []

    if k == 13:
        # HK Lemma 5.6 (|f| = 13):
        # t(c) in {(3), (6^_3_6), (6^656_6), (6^_9_6)}, |S_(3)| <= 2.
        # By 2.3(0), a 3-face on a 13-face cannot touch a 9-face (13+3+9-4 = 21) -> fr_f(3) <= 3/4 (ch = 3/2).
        allowed = {"(3)^3/2", "(3)^7/5", "(3)^4/3", "(6^_3_6)", "(6^656_6)", "(6^_9_6)"}
        sc = only_allow(allowed) + [(s3_base, None, 2)]
        subcases.append(("k13", sc, None))

    elif k == 12:
        # HK Lemma 5.6 (|f| = 12):
        # t(c) in T := {(3), (5), (3,5), (3,5,3)}.
        allowed = {"(3)^3/2", "(3)^7/5", "(3)^4/3", "(5)", "(3,5)^8/3", "(3,5)^7/3", "(3,5,3)"}
        c_base = only_allow(allowed)
        # (a) |S_(3,5,3)| = 1 => all others 0
        subcases.append(("k12.a", c_base + [({"(3,5,3)": 1}, 1, 1), (s3_base, None, 0), (s35_base, None, 0), ({"(5)": 1}, None, 0)], None))
        # (b) |S_(3,5)| = 1 => |S_(3,5)| + |S_(3)| + |S_(5)| = 1
        subcases.append(("k12.b", c_base + [(s35_base, 1, 1), ({"(3,5,3)": 1}, None, 0), (s3_base, None, 0), ({"(5)": 1}, None, 0)], None))
        # (c) |S_(5)| >= 1 => |S_(3)| = |S_(3,5)| = |S_(3,5,3)| = 0
        subcases.append(("k12.c", c_base + [({"(5)": 1}, 1, None), (s3_base, None, 0), (s35_base, None, 0), ({"(3,5,3)": 1}, None, 0)], None))
        # (d) |S_(5)| = 0 => |S_(3)| <= 3, others 0
        subcases.append(("k12.d", c_base + [({"(5)": 1}, None, 0), (s35_base, None, 0), ({"(3,5,3)": 1}, None, 0), (s3_base, None, 3)], None))

    elif k == 11:
        # HK Lemma 5.6 (|f| = 11):
        # By 2.3(0) & Lemma 5.4(3b): for (3,5), f1 not adjacent to 9-face => fr_f(c) = 7/9 (ch = 7/3), so (3,5)^8/3 is excluded.
        # Also for T \ T'', non-T' clusters are in T'' = {(5), (6^656_6)} which have rate <= 1/2.
        allowed = {
            "(3)^3/2", "(3)^7/5", "(3)^4/3", "(5)", "(3,5)^7/3",
            "(3,5,3)", "(3,5^3)", "(6,3,6)", "(3,6)", "(6^656_6)", "(9,5^3,3)", "(9,3,6)"
        }
        c_base = only_allow(allowed)
        s_h1 = {"(6,3,6)": 1, "(9,5^3,3)": 1, "(9,3,6)": 1}
        s_h2 = {"(3,6)": 1, "(3,5^3)": 1}
        s_tpp = {"(5)": 1, "(6^656_6)": 1}

        # (a) |S_{(6,3,6)}| + |S_{(9,5^3,3)}| + |S_{(9,3,6)}| = 1 => T' = 0
        subcases.append(("k11.a", c_base + [(s_h1, 1, 1), (s_h2, None, 0), (s3_base, None, 0), (s35_base, None, 0), ({"(3,5,3)": 1}, None, 0)], None))
        # (b) |S_{(3,6)}| + |S_{(3,5^3)}| = 1 => T' = 0
        subcases.append(("k11.b", c_base + [(s_h1, None, 0), (s_h2, 1, 1), (s3_base, None, 0), (s35_base, None, 0), ({"(3,5,3)": 1}, None, 0)], None))
        # (c) |S_{(3,5,3)}| = 1 => |S_(3)| <= 1, |S_(5)| = 0
        subcases.append(("k11.c", c_base + [(s_h1, None, 0), (s_h2, None, 0), ({"(3,5,3)": 1}, 1, 1), (s35_base, None, 0), (s3_base, None, 1), ({"(5)": 1}, None, 0)], None))
        # (d) |S_{(3,5)}| = 1 => |S_(3)| <= 1
        subcases.append(("k11.d", c_base + [(s_h1, None, 0), (s_h2, None, 0), ({"(3,5,3)": 1}, None, 0), (s35_base, 1, 1), (s3_base, None, 1)], None))
        # (e) |S_(5)| + |S_(6^656_6)| >= 1 => |S_(3)| <= 1
        subcases.append(("k11.e", c_base + [(s_h1, None, 0), (s_h2, None, 0), ({"(3,5,3)": 1}, None, 0), (s35_base, None, 0), (s_tpp, 1, None), (s3_base, None, 1)], None))
        # (f) |S_(5)| + |S_(6^656_6)| = 0 => |S_(3)| <= 4
        subcases.append(("k11.f", c_base + [(s_h1, None, 0), (s_h2, None, 0), ({"(3,5,3)": 1}, None, 0), (s35_base, None, 0), (s_tpp, None, 0), (s3_base, None, 4)], None))

    elif k == 10:
        # HK Lemma 5.6 (|f| = 10):
        # By Lemma 5.4(1c): for |f| = 10, if t(c) = (3), fr_f(c) <= 2/3 (ch <= 4/3),
        # and if |S_(3)| == 5, f is not adjacent to a 10-face so ch_f(c) = 6/5.
        # By Lemma 5.4(3b): for (3,5), f1 not adjacent to 9-face => fr_f(c) = 7/9 (ch = 7/3).
        allowed = {
            "(3)^4/3", "(5)", "(3,5)^7/3", "(3,5,3)", "(3,5^3)",
            "(6,3,6)", "(3,5,6,3)", "(3,6)", "(6^6_5^6_6)", "(3,6,5)"
        }
        c_base = only_allow(allowed)
        s_a = {"(3,6,5)": 1, "(3,5,6,3)": 1, "(6^6_5^6_6)": 1}
        s_b = {"(3,6)": 1, "(6,3,6)": 1}
        s_c = {"(3,5^3)": 1}
        s_d = {"(3,5,3)": 1}
        s_e = {"(3,5)^7/3": 1}
        s_f = {"(5)": 1}

        # (a) |S_(3,6,5)| + |S_(3,5,6,3)| + |S_(6^65^66)| = 1 => all others 0
        subcases.append(("k10.a", c_base + [(s_a, 1, 1), (s_b, None, 0), (s_c, None, 0), (s_d, None, 0), (s_e, None, 0), (s_f, None, 0), (s3_base, None, 0)], None))
        # (b) |S_(3,6)| + |S_(6,3,6)| = 1 => |S_(3)| <= 1, others 0
        subcases.append(("k10.b", c_base + [(s_a, None, 0), (s_b, 1, 1), (s_c, None, 0), (s_d, None, 0), (s_e, None, 0), (s_f, None, 0), (s3_base, None, 1)], None))
        # (c) |S_(3,5^3)| = 1 => |S_(3)| <= 1, others 0
        subcases.append(("k10.c", c_base + [(s_a, None, 0), (s_b, None, 0), (s_c, 1, 1), (s_d, None, 0), (s_e, None, 0), (s_f, None, 0), (s3_base, None, 1)], None))
        # (d) |S_(3,5,3)| = 1 => |S_(3)| <= 2, others 0
        subcases.append(("k10.d", c_base + [(s_a, None, 0), (s_b, None, 0), (s_c, None, 0), (s_d, 1, 1), (s_e, None, 0), (s_f, None, 0), (s3_base, None, 2)], None))
        # (e) |S_(3,5)| = 1 => |S_(3)| <= 2, others 0
        subcases.append(("k10.e", c_base + [(s_a, None, 0), (s_b, None, 0), (s_c, None, 0), (s_d, None, 0), (s_e, 1, 1), (s_f, None, 0), (s3_base, None, 2)], None))
        # (f) |S_(5)| = 1 => |S_(3)| <= 2, others 0
        subcases.append(("k10.f", c_base + [(s_a, None, 0), (s_b, None, 0), (s_c, None, 0), (s_d, None, 0), (s_e, None, 0), (s_f, 1, 1), (s3_base, None, 2)], None))
        # (g1) only (3), |S_(3)| <= 4 (ch_f(3) <= 4/3)
        subcases.append(("k10.g1", c_base + [(s_a, None, 0), (s_b, None, 0), (s_c, None, 0), (s_d, None, 0), (s_e, None, 0), (s_f, None, 0), (s3_base, None, 4)], None))
        # (g2) only (3), |S_(3)| == 5 (by 2.3(0) no 10-face adjacent, so ch_f(3) = 6/5 per Lemma 5.4(1c))
        subcases.append(("k10.g2", c_base + [(s_a, None, 0), (s_b, None, 0), (s_c, None, 0), (s_d, None, 0), (s_e, None, 0), (s_f, None, 0), (s3_base, 5, 5)], {"(3)^4/3": Fraction(6, 5)}))

    worst = (-np.inf, None, None)
    for name, sc, overrides in subcases:
        v, w = solve_small_k_milp(k, augment(sc), charge_overrides=overrides)
        if v > worst[0] + 1e-12:
            worst = (v, w, name)
    return worst


def solve_for_k(k):
    if k in (17, 18):
        worst = (-np.inf, None, None)
        for name, ex in lit.subcases("paper").items():
            v, w = ilps_gemini.solve_ip(k, augment(ex), use_F=True)
            if v > worst[0] + 1e-12: worst = (v, w, name)
        return worst
    elif 10 <= k <= 13:
        return solve_small_k(k)
    v, w = ilps_gemini.solve_ip(k, augment([]))
    return v, w, None

if __name__ == "__main__":
    nvar = sum(len(v) for v in variants.values())
    print(f"{nvar} degraded variants for {len(variants)} cluster types; not degraded: {skipped}")
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    hi = int(sys.argv[3]) if len(sys.argv) > 3 else 71
    bad = []
    print(f"{'k':>3} {'target':>6} {'max total':>9} {'ch*':>8}  worst case / witness")
    for k in range(lo, hi + 1):
        if k in POWERS_OF_2: continue
        v, w, c = solve_for_k(k)
        ch = 4 - k + v
        if ch > TOL: bad.append(k)
        if k <= 22 or ch > TOL:
            print(f"{k:3d} {k-4:6d} {v:9.3f} {ch:+8.3f}  {'OK ' if ch<=TOL else 'POS'} {c or ''} {w['clusters'] if w and ch>TOL else ''}")
    print("failing k:", bad)
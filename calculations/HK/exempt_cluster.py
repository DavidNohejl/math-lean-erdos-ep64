#!/usr/bin/env python3
"""
Per-cluster treatment of the exempt edge e0 in the HK integer programs.

Model: e0 is an edge of at most one cluster (clusters are near-disjoint, HK Lemma 3.4) and e0 not in E(f).
That cluster behaves as a *degraded* copy: only detours avoiding e0 count, i.e. Omega' = Omega(H - e), with M' = max Omega'.
For every edge e we get a variant (deduplicated by Omega').  The IP gets, for every cluster type X and variant v, an extra
integer variable X*v with the same |P| and charge, the reduced M' / Omega', counted in every sub-case constraint that
mentions X, and the global constraint  sum of all X*v <= 1.

Conventions (same as pseudo_all.py): 3-face clusters use their 9-/10-face pseudocluster (assumed pairing, see README),
M of those is the pseudocluster maximum.  Types whose name cannot be turned into a face-size chain are NOT degraded.
Usage: python exempt_cluster.py [paper] [kmin kmax]
"""
import sys, copy
from fractions import Fraction
import numpy as np
import calculations.HK.ilps as ilps_gemini, lit
from calculations.HK.ilps import CLUSTER_DATA, IDX, POWERS_OF_2, TOL
from omega_check import parse
from slack_per_cluster import analyse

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

def solve_for_k(k):
    if k in (17, 18):
        worst = (-np.inf, None, None)
        for name, ex in lit.subcases("paper").items():
            v, w = ilps_gemini.solve_ip(k, augment(ex), use_F=True)
            if v > worst[0] + 1e-12: worst = (v, w, name)
        return worst
    v, w = ilps_gemini.solve_ip(k, augment([]))
    return v, w, None

if __name__ == "__main__":
    nvar = sum(len(v) for v in variants.values())
    print(f"{nvar} degraded variants for {len(variants)} cluster types; not degraded: {skipped}")
    lo = int(sys.argv[2]) if len(sys.argv) > 2 else 14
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

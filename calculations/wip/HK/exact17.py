#!/usr/bin/env python3
"""
Exact (no contiguity assumption) check for |f| = 17: enumerate every multiset of S_F clusters with
  sum |P| + |V_s| = 17,  >= 2 clusters,  the paper's sub-case constraints,  total(f) > 13,
and test whether 15 (a 32-cycle) lies in the exact sumset of the extension sets of the chosen clusters
(clusters assumed pairwise disjoint, as in the paper's Lemma 3.4).  Survivors are the multisets the
paper's argument does not exclude.
  ext-set model A  'paper' : Omega sets of Lemma 4.1 as transcribed (conservative subsets)
  ext-set model B  'true'  : brute-force sets from omega_check.py for chain clusters, and for the 3-face
                             clusters the pseudocluster including the adjacent 9-/10-face
"""
import sys, itertools
from fractions import Fraction
import calculations.wip.HK.ilps_gemini as ilps_gemini, calculations.wip.HK.lit as lit
from calculations.wip.HK.ilps_gemini import CLUSTER_DATA, NAMES, SF_NAMES, IDX, TOL
from calculations.wip.HK.omega_check import omega, parse

K = 17
TARGET = 15      # 32 - 17
PSEUDO = {"(3)^3/2": (3, 9), "(3)^7/5": (3, 10), "(3)^4/3": (10, 3, 10),
          "(3,5)^8/3": (9, 3, 5), "(3,5)^7/3": (10, 3, 5)}

def ext_sets(model):
    E = {}
    for cd in CLUSTER_DATA:
        n = cd[0]
        if n not in SF_NAMES: continue
        if model == "paper":
            E[n] = set(cd[5])
        else:
            if n in PSEUDO: E[n] = omega(PSEUDO[n])[0]
            else:
                sz = parse(n)
                E[n] = omega(sz)[0] if sz else set(cd[5])
    return E

def sumset_mask(items, E):
    m = 1
    for n in items:
        s = 0
        for e in E[n]: s |= (m << e)
        m = s
    return m

def enumerate_survivors(extra, model, limit=10**7):
    E = ext_sets(model)
    types = [n for n in SF_NAMES]
    P = {n: CLUSTER_DATA[IDX[n]][1] for n in types}
    C = {n: float(CLUSTER_DATA[IDX[n]][6]) for n in types}
    ratio = lambda n: C[n] / P[n]
    types.sort(key=lambda n: -ratio(n))
    maxr = [max([1/3] + [ratio(n) for n in types[i:]]) for i in range(len(types) + 1)]
    out = []; seen = [0]
    def check_extra(cnt, vs):
        for d, lo, hi in extra:
            s = sum(c * cnt.get(n, 0) for n, c in d.items())
            if lo is not None and s < lo - 1e-9: return False
            if hi is not None and s > hi + 1e-9: return False
        return True
    def rec(i, rem, tot, chosen):
        seen[0] += 1
        if seen[0] > limit: raise RuntimeError("limit")
        if tot + rem * maxr[i] <= 13 + TOL: return
        if rem == 0 or i == len(types):
            vs = rem
            T = tot + vs / 3
            if T <= 13 + TOL or len(chosen) < 2: return
            cnt = {}
            for n in chosen: cnt[n] = cnt.get(n, 0) + 1
            if not check_extra(cnt, vs): return
            if (sumset_mask(chosen, E) >> TARGET) & 1: return      # a 32-cycle exists
            out.append((T, dict(cnt), vs)); return
        n = types[i]
        # use n j times, then move on
        j = 0
        while True:
            rec(i + 1, rem - j * P[n], tot + j * C[n], chosen + [n] * j)
            j += 1
            if j * P[n] > rem: break
    rec(0, K, 0.0, [])
    return out

if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "paper"
    for model in ("paper", "true"):
        print(f"\n##### ext-set model = {model}   (sub-case mode = {mode})")
        for name, extra in lit.subcases(mode).items():
            surv = enumerate_survivors(extra, model)
            surv.sort(key=lambda t: -t[0])
            print(f"  {name:32s} survivors with total>13: {len(surv)}" +
                  (f"   best {surv[0][0]:.3f} {surv[0][1]} V_s={surv[0][2]}" if surv else ""))

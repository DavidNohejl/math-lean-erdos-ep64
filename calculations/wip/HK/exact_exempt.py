#!/usr/bin/env python3
"""
Exact (sumset) check with a possibly degraded cluster, for k = 17 and 19.

Enumerates every multiset of clusters with  sum|P| + |V_s| = k,  >= 2 active clusters (S_F for k=17,18; S_P for k>=19),
the paper's sub-case constraints for k=17 (eq. 23 for k=19), total(f) > k-4, and keeps it as a SURVIVOR iff no dyadic length
2^m - k (m <= 7) lies in the sumset of the extension sets of the active clusters (+ beta clusters {0,6}) -- i.e. iff the
disjoint-detour argument produces no forbidden cycle.  Sumsets are monotone (0 in every Omega), so partial sums prune.

degrade=True adds, for every cluster type, the variants Omega(H - e) (see exempt_cluster.py), at most one copy in total.
Extension sets: 3-face clusters -> pseudocluster Omega (assumed pairing), other clusters -> table Omega (paper), starred -> Omega'.
"""
import sys, time
import calculations.wip.HK.exempt_cluster as ex
import calculations.wip.HK.ilps as ilps, calculations.wip.HK.lit as lit
from calculations.wip.HK.ilps import CLUSTER_DATA, TOL, POWERS_OF_2
from calculations.wip.HK.omega_check import omega

BETA = {"(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)"}

def ext_of(cd):
    n = cd[0]
    if "*" in n: return set(cd[5])
    if n in ex.PSEUDO: return omega(ex.PSEUDO[n])[0]
    return set(cd[5])

def run(k, extra, degrade, limit=5 * 10**6):
    active_col = 3 if k in (17, 18) else 2
    targets = [m - k for m in (32, 64, 128) if m - k > 0]
    rows = [cd for cd in CLUSTER_DATA if degrade or "*" not in cd[0]]
    E = {cd[0]: ext_of(cd) for cd in rows}
    P = {cd[0]: cd[1] for cd in rows}
    C = {cd[0]: float(cd[6]) for cd in rows}
    act = {cd[0]: bool(cd[active_col]) for cd in rows}
    use = {n: (act[n] or n in BETA) for n in E}
    names = [n for n in E if not any((k + o) in POWERS_OF_2 for o in E[n])]    # single-cluster exclusion
    ratio = lambda n: C[n] / P[n]
    names.sort(key=lambda n: -ratio(n))
    maxr = [max([1 / 3] + [ratio(n) for n in names[i:]]) for i in range(len(names) + 1)]
    thr = k - 4
    tmask = sum(1 << t for t in targets)
    out = []; cnt = [0]
    def ok_extra(c):
        for d, lo, hi in extra:
            s = sum(co * c.get(n, 0) for n, co in d.items())
            if lo is not None and s < lo - 1e-9: return False
            if hi is not None and s > hi + 1e-9: return False
        return True
    def rec(i, rem, tot, chosen, mask, nact, nstar):
        cnt[0] += 1
        if cnt[0] > limit: raise RuntimeError("search limit")
        if tot + rem * maxr[i] <= thr + TOL: return
        if rem == 0 or i == len(names):
            T = tot + rem / 3
            if T <= thr + TOL or nact < 2: return
            c = {}
            for n in chosen: c[n] = c.get(n, 0) + 1
            if ok_extra(c): out.append((T, c, rem))
            return
        n = names[i]; j = 0
        m2, na2 = mask, nact
        while True:
            if j > 0:
                if "*" in n and nstar + j > 1: break
                if use[n]:
                    s = 0
                    for e in E[n]: s |= (m2 << e)
                    m2 = s
                    if m2 & tmask: break                       # forbidden cycle already: j or more copies impossible
                na2 = nact + (j if act[n] else 0)
            if j * P[n] > rem: break
            rec(i + 1, rem - j * P[n], tot + j * C[n], chosen + [n] * j, m2, na2, nstar + (j if "*" in n else 0))
            j += 1
    rec(0, k, 0.0, [], 1, 0, 0)
    out.sort(key=lambda t: -t[0])
    return out, cnt[0]

def fmt(c): return {n: v for n, v in c.items()}

if __name__ == "__main__":
    k = int(sys.argv[1]); degrade = (sys.argv[2] == "deg")
    t0 = time.time()
    if k == 17:
        cases = lit.subcases("paper")
        cases = {n: ex.augment(e) if degrade else e for n, e in cases.items()}
    elif k == 19:
        d = {"(3,5)^8/3": 1}
        for s in ex.STAR.get("(3,5)^8/3", []): d[s] = 1
        cases = {"eq.(23)": [(d if degrade else {"(3,5)^8/3": 1}, None, 1)]}
    else:
        raise SystemExit("k in {17, 19}")
    tot = 0
    for name, extra in cases.items():
        surv, nodes = run(k, extra, degrade)
        tot += len(surv)
        print(f"{name:32s} survivors={len(surv):3d} nodes={nodes}" + (f"   best {surv[0][0]:.3f} {fmt(surv[0][1])} V_s={surv[0][2]}" if surv else ""), flush=True)
    print(f"k={k} degrade={degrade}: total survivors {tot}   ({time.time()-t0:.1f}s)")

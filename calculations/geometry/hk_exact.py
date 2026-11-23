#!/usr/bin/env python3
"""
hk_exact.py - exact-sumset version of the HK "no 2^m-cycle" budget (Section 4 / Section 5 integer programs).
 
WHY THIS EXISTS
---------------
HK Corollary 4.5 turns "G has no 2^m-cycle" into ONE linear row of the integer program:
 
        sum_X |S_X| * M_X  +  6*beta   <=   alpha(k) - k - 1                      (the "M-budget")
 
That row is justified by Lemma 4.2/4.3: if every cluster's extension set Omega_X is an interval
[0, M_X] (with a few excluded values), then the set of achievable extensions of the face f is the
whole interval [0, L], L = sum M_X, so a 2^m-cycle exists as soon as alpha(k)-k <= L.
 
It is only valid when Omega_X has (essentially) no gaps.  The "pseudo" clusters
        (3)^3/2, (3)^7/5, (3)^4/3, (3,5)^8/3, (3,5)^7/3
(a 3-face next to f whose neighbouring 9-/10-face is NOT inside any cluster, HK Lemma 5.4/5.8) have
a much larger true extension set with gaps, e.g. 3-face + free 9-face:   Omega = {0, 1, 6, 7}.
Plugging M = 7 into the M-budget (the old ilps.py `PSEUDO_M`) is therefore not a lemma.
 
WHAT WE DO INSTEAD
------------------
We drop the M-shortcut and test the real condition directly:
 
    a configuration (multiset of clusters on the boundary of f) is realisable only if
        no target  2^m - k  (4 <= 2^m <= 128, 2^m > k)  is a subset-sum  w_1 + ... + w_n,
        w_i in Omega_(cluster i)                           [every Omega contains 0]
 
i.e. the cycle of length k + sum(w_i) exists whenever the sum is reachable (clusters are pairwise
disjoint, so their detours can be combined).  The search is an exhaustive DFS over cluster
multiplicities, carrying the reachable-sum set as a bitmask; adding a cluster can only add reachable
sums (0 is in every Omega), so a branch is pruned the moment a target bit appears.
 
Facts the model relies on (all sound, i.e. they only ever lose feasible configurations when they are
true statements about a counterexample G):
  (A) Omega of an ordinary cluster = HK Lemma 4.1 (proved lower bound for the extension set).
  (B) Omega of a pseudo cluster = subset-sums of the faces next to f, computed by `chain_omega`.
      Faces adjacent to f replace a stretch of f by a detour of |face|-1 edges, and a union of faces
      replaces it by the outer boundary of the union, so
            extension = sum(|face|-2) - 2 * (number of adjacent pairs among the chosen faces),
      valid only if no unchosen 3-face is enclosed (that would leave a hole).
  (C) Different clusters are disjoint (HK 3.4 for ordinary pairs).  THIS IS THE UNPROVEN PART FOR
      PSEUDO CLUSTERS - see "OPEN ASSUMPTION" below.
 
OPEN ASSUMPTION (not proved here, not proved in HK either)
----------------------------------------------------------
A pseudo cluster's big face (9 or 10) is assumed to be usable together with the detours of every
OTHER cluster in Pi_f.  HK prove such disjointness only for specific pairs (Lemma 3.14, 2.3(6)) and then
use it case by case (their eqs (27), (33), (36), (42), (44)).  We cover pseudo-vs-pseudo interference
completely (two 3-faces SHARING one big face, and two big faces ADJACENT to each other - see
`pair_types`), and an experiment showed the k=17..19 results do not depend on the combination subsets,
only on "a free 9/10-face contributes +7/+8".  What remains to be proved is pseudo-vs-ORDINARY
cluster interference (a big face adjacent to, e.g., a 5- or 6-face of another cluster).
 
NOT MODELLED
------------
* The edge-exempt variant (slack != 0).  "One exempt edge = one extra unit of budget" has no derivation;
  an exempt edge must shrink specific Omegas (degraded clusters, see claude/k14_check.md), not move the
  budget.  Asking for slack != 0 raises an error on purpose.
* k = 14, 15 (HK Lemma 5.6 hand cases): handled by ilps.py's ordinary MILP.
* The single-cluster / no-cluster case |Pi_f(S)| <= 1: covered by HK Lemma 5.7 (see
  `ilps.lemma_5_7_bound`), the caller takes the max.
"""
 
import itertools, os, sys
from fractions import Fraction

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.abspath(os.path.join(_HERE, "..", "ilp")))
import ilps
 
TARGET_POWERS = (4, 8, 16, 32, 64, 128)
SCALE = 30                      # lcm of all charge denominators (2,3,5,6) -> exact integer arithmetic
 
# ---------------------------------------------------------------------------------------------
# Pseudo clusters.  Each entry: chain of faces consecutive on f, the free big face LAST,
# and the size of that big face.  (3,5)^* put the 5-face before the 3-face: chain = [5, 3, big].
# ---------------------------------------------------------------------------------------------
PSEUDO_CHAINS = {
    "(3)^3/2":   ([3, 9], 9),
    "(3)^7/5":   ([3, 10], 10),
    "(3,5)^8/3": ([5, 3, 9], 9),
    "(3,5)^7/3": ([5, 3, 10], 10),
}
# (3)^4/3: 3-face flanked by TWO 10-faces.  We use a conservative sub-chain (see k14/PSEUDO_M history,
# the old table said M=11, the full chain 10,3,10 gives 13).  Sharing/adjacency pairs are not built for it.
FOUR_THIRDS_CHAIN = [10, 3, 10]
 
 
def chain_omega(sizes):
    """Extension set of a chain of faces that are consecutive on f (sizes in order along f).
 
    Adjacency inside the chain: consecutive faces share the spoke edge; the two neighbours of a
    3-face other than f are adjacent to each other (they meet at the apex of the triangle).
    A subset S of faces is usable iff no unchosen 3-face has both of its chain-neighbours chosen
    (the union would then enclose the triangle and the boundary would not be a simple cycle).
    Extension of S = sum(|face|-2) - 2*#adjacent pairs inside S  (cycle length = |f| + extension).
    """
    n = len(sizes)
    adj = {(i, i + 1) for i in range(n - 1)}
    adj |= {(i - 1, i + 1) for i in range(1, n - 1) if sizes[i] == 3}
    out = {0}
    for r in range(1, n + 1):
        for sel in itertools.combinations(range(n), r):
            chosen = set(sel)
            if any(sizes[i] == 3 and i not in chosen and i - 1 in chosen and i + 1 in chosen
                   for i in range(1, n - 1)):
                continue                                   # would enclose an unchosen triangle
            ext = sum(sizes[i] - 2 for i in sel) - 2 * sum(1 for a, b in adj if a in chosen and b in chosen)
            out.add(ext)
    return out
 
 
def pair_types(share=True, adjacent=True):
    """Extra 'pair' cluster types: two pseudo clusters whose big faces interact.
 
    share    : both 3-faces flank the SAME big face (chain  A_small + [big] + reversed(B_small)),
               e.g. (3,9,3), (5,3,9,3).  Same big size only.  (5,3,big,3,5) is a genuine cluster
               of HK's list, so the (3,5)+(3,5) pair is skipped.
    adjacent : the two big faces are adjacent to each other, both adjacent to f
               (chain  A + reversed(B)).  Two adjacent 9-faces are impossible (HK 2.3(5)).
    A pair counts as two clusters for the S_X bookkeeping (see `Type.comps`).
    A configuration is realisable if SOME arrangement avoids the targets, so singletons and pairs are
    all offered to the search as alternatives (union of arrangements = sound direction).
    """
    data = {c[0]: c for c in ilps.CLUSTER_DATA}
    out = []
    for a, b in itertools.combinations_with_replacement(PSEUDO_CHAINS, 2):
        (ca, ga), (cb, gb) = PSEUDO_CHAINS[a], PSEUDO_CHAINS[b]
        arrangements = []
        if share and ga == gb and not (a.startswith("(3,5)") and b.startswith("(3,5)")):
            arrangements.append(("~", ca[:-1] + [ca[-1]] + cb[:-1][::-1]))
        if adjacent and not (ga == 9 and gb == 9):
            arrangements.append(("|", ca + cb[::-1]))
        for sym, chain in arrangements:
            comps = {a: 1}
            comps[b] = comps.get(b, 0) + 1
            out.append(Type(f"[{a}{sym}{b}]", data[a][1] + data[b][1], data[a][6] + data[b][6],
                            True, chain_omega(chain), comps))
    return out
 
 
class Type:
    """One kind of object the search can place on the boundary of f."""
    __slots__ = ("name", "P", "ch", "ch30", "active", "omega", "comps")
 
    def __init__(self, name, P, ch, active, omega, comps):
        self.name, self.P, self.ch, self.active, self.omega, self.comps = name, P, ch, active, set(omega), comps
        self.ch30 = int(Fraction(ch) * SCALE)              # exact: all HK charges have denominators | 30
 
 
def build_types(k, use_F, omega_mode, share, adjacent):
    """All placeable types.
 
    omega_mode 'paper': Lemma 4.1 sets everywhere (pseudo clusters get {0,1} / [0,3]).  This
                        reproduces ilps.py paper-mode numbers and is the validation baseline.
    omega_mode 'exact': pseudo clusters get their true chain Omega (see module docstring).
 
    active = in S_F (k = 17, 18) or in S_P (k >= 19): only these may be combined (HK 3.4(2),(3)).
    The three beta clusters (6^3 6), (6^3 6,5), (6^9 6) are not in S_P/S_F; HK 3.4(4) only guarantees
    their *chain* is disjoint from the others, which gives extension {0, 6} each (the "6*beta" term).
    Everything else inactive contributes no extension (Omega = {0}).
    """
    beta = set(ilps.BETA_NAMES)
    types = []
    for cd in ilps.CLUSTER_DATA:
        name = cd[0]
        active = cd[3] if use_F else cd[2]
        if omega_mode == "exact" and name in PSEUDO_CHAINS:
            om = chain_omega(PSEUDO_CHAINS[name][0])
        elif omega_mode == "exact" and name == "(3)^4/3":
            om = chain_omega(FOUR_THIRDS_CHAIN)
        else:
            om = set(cd[5])
        if not active:
            om = {0, 6} if name in beta else {0}
        types.append(Type(name, cd[1], cd[6], active, om, {name: 1}))
    if omega_mode == "exact" and (share or adjacent):
        types += pair_types(share, adjacent)
    return types
 
 
def max_total(k, extra=(), use_F=False, omega_mode="exact", share=True, adjacent=True):
    """max total(f) over all realisable configurations with >= 2 active clusters.
 
    Returns (value as Fraction, witness {type name: multiplicity} or None).
    extra = list of (coeff dict over S_X names, lo, hi) exactly like ilps.solve_ip / lit.py;
    a pair type counts once for each of its two component names.
    The case |Pi_f| <= 1 is NOT included (Lemma 5.7, caller takes the max).
    """
    types = build_types(k, use_F, omega_mode, share, adjacent)
    types.sort(key=lambda t: -Fraction(t.ch30, t.P))       # best charge density first -> strong pruning
    n = len(types)
    third = SCALE // 3                                     # a free vertex contributes 1/3
    # density[i] = best ch30-per-vertex still available from type i on (vertices included)
    dens = [max([third] + [Fraction(t.ch30, t.P) for t in types[i:]]) for i in range(n + 1)]
 
    targets = [p - k for p in TARGET_POWERS if p > k]
    tmask = sum(1 << t for t in targets)
    full = (1 << (max(TARGET_POWERS) - k + 1)) - 1         # sums above the largest target are irrelevant
    comp_of = {t.name: t.comps for t in types}
    act_of = {t.name: t.active for t in types}
    best = [-1, None]
 
    def shifted(mask, omega):
        out = 0
        for w in omega:
            out |= mask << w
        return out & full
 
    def count(counts, coeffs):                             # value of one linear row of `extra`
        return sum(c * m * coeffs.get(nm, 0) for tn, c in counts.items() for nm, m in comp_of[tn].items())
 
    def n_active(counts):
        return sum(c * sum(comp_of[tn].values()) for tn, c in counts.items() if act_of[tn])
 
    def rec(i, rem, tot30, mask, counts):
        if tot30 + rem * dens[i] <= best[0]:               # branch and bound
            return
        if i == n:
            if n_active(counts) < 2:                       # |Pi_f| <= 1 belongs to Lemma 5.7
                return
            for coeffs, lo, hi in extra:
                v = count(counts, coeffs)
                if (lo is not None and v < lo) or (hi is not None and v > hi):
                    return
            val = tot30 + rem * third
            if val > best[0]:
                best[0], best[1] = val, dict(counts)
            return
        t = types[i]
        m, c = mask, 0
        while True:
            if c > 0:
                if rem < c * t.P:
                    break
                if t.omega != {0}:
                    m = shifted(m, t.omega)
                if m & tmask:                              # a 2^m-cycle is now reachable: dead branch
                    break
                counts[t.name] = c
                if any(hi is not None and count(counts, co) > hi for co, lo, hi in extra):
                    del counts[t.name]                     # upper bounds on counts only get worse
                    break
            rec(i + 1, rem - c * t.P, tot30 + c * t.ch30, m, counts)
            c += 1
        counts.pop(t.name, None)
 
    rec(0, k, 0, 1, {})
    return Fraction(best[0], SCALE), best[1]
 
 
def selftest(ks=range(17, 25)):
    """Regression test of the search itself (not of the pseudo-cluster claim).
 
    With omega_mode='paper' the exact sumset search must give the same optimum as the paper-literal MILP
    (ilps.solve_for_k(k,'paper')), once the Lemma 5.7 floor is applied.  Lemma 4.2 says the two dyadic tests
    coincide when every Omega is an interval-minus-gaps and there are >= 2 clusters, so any mismatch means a bug
    in this file (or in ilps.py), not a mathematical difference.
    """
    import lit
    ok = True
    for k in ks:
        if k in (17, 18):
            cases = [(ex, True) for ex in lit.subcases("paper").values()]
        else:
            cases = [([({"(3,5)^8/3": 1}, None, 1)] if k == 19 else [], False)]
        dfs = max((max_total(k, ex, uf, omega_mode="paper")[0] for ex, uf in cases))
        dfs = max(float(dfs), ilps.lemma_5_7_bound(k))
        milp_val = ilps.solve_for_k(k, "paper")[0]
        flag = abs(dfs - milp_val) < 1e-9
        ok &= flag
        print(f"k={k:2d}  exact(paper Omega)={dfs:8.4f}   paper MILP={milp_val:8.4f}   {'match' if flag else 'MISMATCH'}")
    return ok
 
 
if __name__ == "__main__":
    import sys
    sys.exit(0 if selftest() else 1)
 
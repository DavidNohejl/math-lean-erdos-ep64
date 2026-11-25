#!/usr/bin/env python3
"""
verify_virtual11_minimal.py — Minimal Lean-friendly stdlib-only verifier for Lemma 3
of the Universal Virtual-11 Reduction (companion to `verify_e4_virtual11.py`).

Simplifies the full 3,285-state / 9-class / rho = 17/18 proof down to just:
  - 6 face classes: {'3', '5', '5e', '6', '9', 'X'} (where X merges {7, 10, >=11}
    and plain '5' conservatively absorbs '5b')
  - 3 semi-adjacent values: sg in {0, 1, 3} (merging (6^_3_6) and (6^_9_6) into sg=1)
  - 161 states, 838 edges (30x smaller than the 24,680-edge full automaton!)
  - Exact integer potential phi(u) (scaled by 240, values in [0, 310]) certifying:
      rho = 47/48 < 1   =>   ch*(f_a) <= 4 - |f_a|/48 < 4  for ALL |f_a| >= 3!
  - Also certifies the 162-state / scale-120 variant (rho = 23/24) adding only (5,6,3,6,6).

Eliminated from Lemma 3 (compared to the full 17/18 proof):
  - DROPPED Lemma 2.9(1) completely (0 cases)
  - DROPPED ear quadruples (X, 3, 5e, h) -> replaced by 1 triple (3, 5e, 6) (Cor. 2.3(4))
  - DROPPED (3,3,5,3,3) & (5,3,5,3,5) -> only (9, 3, 5, 3, 9) needed
  - DROPPED 2 of the 4 Cor. 3.3 chains -> only (5,6,3,6,5) and (6,3,6,6,3,6) needed
  - DROPPED Lemma 3.8 & all |g1| >= 5 Lemma 2.15 gluings -> only 1 rigid 0-gluing
    triangle lemma: S_5 + single edge (11,12) of semi-adjacent 3-face => fixed 16-cycle!

Usage:
  uv --directory calculations run python density/verify_virtual11_minimal.py
"""
import os
import sys
import time
from fractions import Fraction as Fr
from itertools import product
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_e4_virtual11 as V11

MIN_CLASSES = ("3", "5", "5e", "6", "9", "X")
FULL_TO_MIN = {
    "3": "3", "5": "5", "5b": "5", "5e": "5e",
    "6": "6", "9": "9", "7": "X", "10": "X", "11": "X",
}


def bad_pair(x, y):
    return (x == "3" and y == "3") or (x in ("5", "5e") and y in ("5", "5e")) or (x == "9" and y == "9")


def bad_triple(x, y, z):
    if y == "3":
        if x in ("5", "5e") and z in ("5", "5e"):
            return True
        if (x in ("5", "5e") and z == "6") or (x == "6" and z in ("5", "5e")):
            return True
        if x == "9" and z == "9":
            return True
    if y == "6" and x == "3" and z == "3":
        return True
    if y == "5e" and x == "3" and z == "3":
        return True
    # Ear on 5e creates (3, 5, 6)-vertex -> Cor. 2.3(4)
    if (x == "3" and y == "5e" and z == "6") or (z == "3" and y == "5e" and x == "6"):
        return True
    return False


def unit_w_min(a, b, c, d, sg):
    """Conservative upper bound on HK Rules (1)-(15) unit charge (depends ONLY on a,b,c,d,sg)."""
    # Vertex charge at (b, c, f_a)
    if (b == "3" and c in ("9", "X")) or (c == "3" and b in ("9", "X")):
        w = Fr(1, 2)
    elif (b == "3" and c == "6") or (c == "3" and b == "6"):
        w = Fr(2, 3)
    elif b == "3" and c in ("5", "5e"):
        w = Fr(2, 3) if d == "3" else Fr(1, 1)
    elif c == "3" and b in ("5", "5e"):
        w = Fr(2, 3) if a == "3" else Fr(1, 1)
    else:
        w = Fr(1, 3)

    # Semi-adjacent bridge charge at (b, c)
    if sg == 1:
        w += Fr(1, 1)      # max(Rule 8 = 1, Rule 7b.ii = 2/3)
    elif sg == 3:
        w += Fr(1, 6)      # Rule 11 = 1/6

    # Adjacent face charge from c (flanked by b, d)
    if c == "3":
        if b == "X" and d == "X":
            w += Fr(2, 5)  # max(Rule 1 = 1/3, Rule 2 = 2/5)
        elif {b, d} == {"9", "X"}:
            w += Fr(1, 2)  # Rule 3
        elif b == "5" or d == "5":
            w += Fr(5, 6) if (d if b == "5" else b) == "9" else Fr(1, 2)
        elif b == "5e" or d == "5e":
            w += Fr(1, 1) if (d if b == "5e" else b) == "9" else Fr(5, 6)
        elif b == "6" and d == "6":
            w += Fr(4, 3)  # Rule 7a
        elif b == "6" or d == "6":
            w += Fr(5, 6) if (d if b == "6" else b) == "9" else Fr(1, 2)
    elif c == "5":
        if b != "3" and d != "3":
            w += Fr(2, 3) if (b == "6" and d == "6") else Fr(1, 3)
    return w


def verify_conservative_projection():
    """Exhaustively prove unit_w_min(proj) >= V11.unit_charge_v11 on every valid 9-class transition."""
    checked = 0
    for a, b, c, d, e in product(V11.CLASSES, repeat=5):
        if (V11.bad_pair_3569(a, b) or V11.bad_pair_3569(b, c) or
                V11.bad_pair_3569(c, d) or V11.bad_pair_3569(d, e)):
            continue
        if (V11.bad_triple_3569(a, b, c) or V11.bad_triple_3569(b, c, d) or
                V11.bad_triple_3569(c, d, e)):
            continue
        for sg in ((0, 1, 2, 3) if (b == "6" and c == "6") else (0,)):
            w_full = V11.unit_charge_v11(a, b, c, d, e, sg)
            sg_min = 1 if sg in (1, 2) else sg
            w_min = unit_w_min(FULL_TO_MIN[a], FULL_TO_MIN[b], FULL_TO_MIN[c], FULL_TO_MIN[d], sg_min)
            assert w_min >= w_full, f"Not conservative on {(a,b,c,d,e,sg)}: {w_min} < {w_full}"
            checked += 1
    print(f"  [OK] Sound projection: unit_w_min >= unit_charge_v11 on all {checked} valid 9-class transitions")


def verify_minimal_geometric_lemmas():
    """Verify the ONLY 3 non-Cor.2.3 geometric lemmas needed by the minimal proof."""
    # 1. Two Cor. 3.3 chains: (5, 6, 3, 6, 5) and (6, 3, 6, 6, 3, 6) (disjoint + all non-consecutive gluings)
    for seq in ((5, 6, 3, 6, 5), (6, 3, 6, 6, 3, 6)):
        faces = V11.build_chain_faces(seq)
        es = set()
        for fc in faces:
            es.update(V11.face_edges(fc))
        assert V11.has_dyadic_cycle(es, (16,)) == 16
        # Check all non-consecutive free-edge gluings
        ecnt = {}
        deg = {}
        for fc in faces:
            for e in V11.face_edges(fc):
                ecnt[e] = ecnt.get(e, 0) + 1
        for u, v in es:
            deg[u] = deg.get(u, 0) + 1
            deg[v] = deg.get(v, 0) + 1
        g_cnt = 0
        for i in range(len(faces)):
            for j in range(i + 2, len(faces)):
                f1_free = [e for e in V11.face_edges(faces[i])[1:] if ecnt[e] == 1 and deg[e[0]] == 2 and deg[e[1]] == 2]
                f2_free = [e for e in V11.face_edges(faces[j])[1:] if ecnt[e] == 1 and deg[e[0]] == 2 and deg[e[1]] == 2]
                for e1 in f1_free:
                    for e2 in f2_free:
                        for mp in ({e2[0]: e1[0], e2[1]: e1[1]}, {e2[1]: e1[0], e2[0]: e1[1]}):
                            ges = {(min(mp.get(a, a), mp.get(b, b)), max(mp.get(a, a), mp.get(b, b)))
                                   for a, b in es if mp.get(a, a) != mp.get(b, b)}
                            assert V11.has_dyadic_cycle(ges, (4, 8, 16)) in (4, 8, 16)
                            g_cnt += 1
        print(f"  [OK] Cor. 3.3 chain {str(seq):18s}: disjoint 16-cycle + all {g_cnt} gluings -> 4/8/16-cycle")

    # 2. Single 0-gluing rigid triangle lemma: S_5 + single edge (11, 12) of semi-adjacent 3-face [11, 6, 12]
    s5_faces = [
        [0, 1, 2, 3, 4], [0, 1, 6, 11, 10, 5], [1, 2, 7, 13, 12, 6],
        [2, 3, 8, 15, 14, 7], [3, 4, 9, 17, 16, 8], [4, 0, 5, 19, 18, 9],
    ]
    s5_es = set()
    for fc in s5_faces:
        s5_es.update(V11.face_edges(fc))
    assert V11.has_dyadic_cycle(s5_es | {(11, 12)}, (16,)) == 16
    print("  [OK] Rigid S_5 + triangle lemma (forbidding adjacent sg=(3,1)): 0 gluings, fixed 16-cycle in S_5 U {(11,12)}")


def build_compressed_automaton(include_56366=False):
    """Build the 161-state (or 162-state) compressed 3-face Virtual-11 automaton."""
    def valid_mems(b, c, d):
        ms = [0]
        if b in ("5", "5e") and c == "3":
            ms.append(1)  # a == '3' (Rule 14b)
        if b == "3" and c in ("5", "5e") and d == "3":
            ms.append(2)  # a == '9' -> forbids e == '9' ((9,3,5,3,9))
        if b == "6" and c == "3" and d == "6":
            ms.append(3)  # a in {5,5e} -> forbids e in {5,5e} [and '6' if include_56366]
            if include_56366:
                ms.append(4)  # a == '6' -> forbids e in {5,5e}
        if b == "3" and c == "6" and d == "6":
            ms.append(6)  # prefix (6, 3, 6, 6)
        if b == "6" and c == "6" and d == "3":
            ms.append(5)  # prefix (6, 3, 6, 6, 3) -> forbids e == '6'
        return ms

    states, st_idx = [], {}
    for b in MIN_CLASSES:
        for c in MIN_CLASSES:
            if bad_pair(b, c):
                continue
            for d in MIN_CLASSES:
                if bad_pair(c, d) or bad_triple(b, c, d):
                    continue
                sg_opts = (0, 1, 3) if (b == "6" and c == "6") else (0,)
                for sg in sg_opts:
                    if sg == 1 and d == "3":
                        continue
                    for mem in valid_mems(b, c, d):
                        s = (b, c, d, sg, mem)
                        st_idx[s] = len(states)
                        states.append(s)

    adj = [[] for _ in states]
    for u, (b, c, d, sg, mem) in enumerate(states):
        a_eff = "3" if mem == 1 else "X"
        w_int = int(unit_w_min(a_eff, b, c, d, sg) * 30)
        for e in MIN_CLASSES:
            if bad_pair(d, e) or bad_triple(c, d, e):
                continue
            if mem == 2 and e == "9":
                continue
            if mem == 3 and e in ("5", "5e"):
                continue
            if include_56366 and mem == 3 and e == "6":
                continue
            if include_56366 and mem == 4 and e in ("5", "5e"):
                continue
            if mem == 5 and e == "6":
                continue

            nmem = 0
            if c in ("5", "5e") and d == "3" and b == "3":
                nmem = 1
            elif c == "3" and d in ("5", "5e") and e == "3" and b == "9":
                nmem = 2
            elif c == "6" and d == "3" and e == "6":
                if b in ("5", "5e"):
                    nmem = 3
                elif include_56366 and b == "6":
                    nmem = 4
            elif c == "3" and d == "6" and e == "6" and b == "6":
                nmem = 6
            elif c == "6" and d == "6" and e == "3" and mem == 6:
                nmem = 5

            nsg_opts = (0, 1, 3) if (c == "6" and d == "6") else (0,)
            for nsg in nsg_opts:
                if nsg == 1 and b == "3":
                    continue
                if sg == 1 and nsg == 1:
                    continue
                if (sg == 3 and nsg == 1) or (sg == 1 and nsg == 3):
                    continue
                nxt = (c, d, e, nsg, nmem)
                v = st_idx.get(nxt)
                if v is not None:
                    adj[u].append((v, w_int))
    return states, adj


def verify_integer_potential(label, include_56366, expected_rho, expected_scale):
    states, adj = build_compressed_automaton(include_56366=include_56366)
    rho, cyc, pot = V11.solve_max_cycle_mean(states, adj)
    assert rho == expected_rho, f"{label}: got {rho}, expected {expected_rho}"
    # Shift potential to be non-negative integers scaled by D
    pmin = min(pot)
    pot0 = [p - pmin for p in pot]
    denoms = {p.denominator for p in pot0} | {rho.denominator, 30}
    D = 1
    for dn in denoms:
        D = D * dn // gcd(D, dn)
    assert D == expected_scale, f"{label}: got scale {D}, expected {expected_scale}"
    phi_int = [int(p * D) for p in pot0]
    rho_int = int(rho * D)
    assert rho_int < D
    # Independent exact integer edge check (identical to Lean `decide`!)
    n_edges = 0
    for u, outs in enumerate(adj):
        for v, w30 in outs:
            w_int = w30 * (D // 30)
            assert phi_int[u] + w_int - rho_int <= phi_int[v], f"Potential failed on edge {u}->{v}"
            n_edges += 1
    print(f"  [OK] {label}: rho = {rho} ({rho_int}/{D}), {len(states)} states, {n_edges} edges, "
          f"integer phi in [0, {max(phi_int)}]")
    return rho


def verify_small_seeds_minimal(rho):
    """Brute-force small seeds k in {3, 4, 5, 6} under the minimal 6-class / 3-sg rules."""
    for k in (3, 4, 5, 6):
        best = Fr(-999)
        for seq in product(MIN_CLASSES, repeat=k - 1):
            full = ("X",) + seq
            ok = True
            for i in range(k):
                a, b, c, d, e = [full[(i + t) % k] for t in range(-2, 3)]
                if bad_pair(b, c) or bad_triple(a, b, c):
                    ok = False; break
                if k >= 5:
                    if b == "3" and c in ("5", "5e") and d == "3" and a == "9" and e == "9":
                        ok = False; break
                    if a in ("5", "5e") and b == "6" and c == "3" and d == "6" and e in ("5", "5e"):
                        ok = False; break
            if not ok:
                continue
            sg_choices = []
            for i in range(k):
                a, b, c, d = [full[(i + t) % k] for t in (-2, -1, 0, 1)]
                if b == "6" and c == "6":
                    opts = [0, 3]
                    if a != "3" and d != "3":
                        opts.append(1)
                    sg_choices.append(opts)
                else:
                    sg_choices.append([0])
            for sgs in product(*sg_choices):
                ok_sg = True
                for i in range(k):
                    s1, s2 = sgs[i], sgs[(i + 1) % k]
                    if (s1 == 1 and s2 == 1) or (s1 == 3 and s2 == 1) or (s1 == 1 and s2 == 3):
                        ok_sg = False; break
                if not ok_sg:
                    continue
                tot = Fr(4 - k)
                for i in range(k):
                    a, b, c, d = [full[(i + t) % k] for t in (-2, -1, 0, 1)]
                    tot += unit_w_min(a, b, c, d, sgs[i])
                if tot > best:
                    best = tot
        bound = Fr(4) - (1 - rho) * k
        assert best <= bound, f"Small seed k={k} failed: {best} > {bound}"
        print(f"  [OK] |f_a| = {k}: exact max ch*(f_a) = {str(best):5s} <= 4 - {k}*{1-rho} = {bound}")


def main():
    t0 = time.time()
    print("=== 1. SOUNDNESS OF 6-CLASS / 3-sg CONSERVATIVE PROJECTION ===")
    verify_conservative_projection()

    print("\n=== 2. MINIMAL GEOMETRIC EXCLUSIONS (ONLY 2 COR.3.3 CHAINS + 1 RIGID S5+TRIANGLE) ===")
    verify_minimal_geometric_lemmas()

    print("\n=== 3. EXACT INTEGER POTENTIAL CERTIFICATES (LEAN-READY) ===")
    rho_min = verify_integer_potential("Ultra-minimal (only 56365 + 636636)", False, Fr(47, 48), 240)
    verify_integer_potential("Compact-scale (+ 56366, scale 120)", True, Fr(23, 24), 120)

    print("\n=== 4. SMALL SEEDS |f_a| in {3, 4, 5, 6} ===")
    verify_small_seeds_minimal(rho_min)
    print(f"\nALL MINIMAL VIRTUAL-11 CHECKS PASSED IN {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()

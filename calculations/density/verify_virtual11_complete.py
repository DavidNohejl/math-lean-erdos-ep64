#!/usr/bin/env python3
"""
verify_virtual11_complete.py — End-to-end mechanical verifier for the
Universal Virtual-11 Proof of Hypothesis E (Edge-Avoiding Erdős–Gyárfás for
3-connected cubic planar graphs).

Verifies all five stages in a single reproducible run:
  Stage 1 (Lemma 3):  Exact rational potential certificate (rho = 17/18, and 20/21
                      without Lemma 2.9(1)) + brute-force small seeds |f_a| in {3,4,5,6}.
  Stage 2 (BH2):      Exhaustive non-consecutive pair gluings in Cor. 3.3 chains,
                      all 60 planar touch patterns of unwritten Lemma 2.15 (|g1| in {3,5,6,7,9}),
                      and sg = 3 adjacency exclusions ((3,6,[sg=3],6) and (3,1)/(3,2)/(3,3)).
  Stage 3 (BH3 / E6): Lemma 2.9(1) Case 1 (p_3^2 typo) + ZERO-FORCED-CHORD cluster-pair
                      disjointness strictly inside f U c1 U c2 across all 561 pairs
                      (S_P x S_P, (3,6)/(3,6,5) x S_F at k in {9,10,17,18}, BETA x ALL_33)
                      + shared non-f face verification.
  Stage 4 (BH4):      Complete STD-mode HK §5 ILP closure (zero PSEUDO_M, zero exemptions)
                      across all 55 values k in [14, 71] \\ {16, 32, 64}.
  Stage 5 (BH1/BH5):  Exact discharge_v11 (hkrules.py) vs. unit_charge_v11 parity +
                      adversarial real-graph test (random 3-connected cubic planar graphs,
                      truncated dodecahedron, C60, and 4-face-at-e0 perturbations).

Usage:
  uv --directory calculations run python density/verify_virtual11_complete.py
"""
import math
import os
import random
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
CALC_DIR = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(CALC_DIR, "ilp"))
sys.path.insert(0, os.path.join(CALC_DIR, "rooted"))

import verify_e4_virtual11 as V11
import ilps_e2c as E
import check_pseudo_disjoint as CPD
import verify_weff_soundness as VWS
import test_single_shift as TSS
from hkrules import G


# ==============================================================================
# STAGE 1: Lemma 3 (Automaton Potential Certificate + Small Seeds)
# ==============================================================================
def run_stage1_lemma3():
    print("=== STAGE 1 (LEMMA 3): VIRTUAL-11 POTENTIAL CERTIFICATE & SMALL SEEDS ===")
    t0 = time.time()
    V11.verify_all_local_exclusions()

    st1, ad1 = V11.build_automaton(use_29=True)
    rho, cyc1, pot1 = V11.solve_max_cycle_mean(st1, ad1)
    assert rho == Fr(17, 18), f"Expected rho=17/18, got {rho}"
    print(f"  [OK] Full automaton ({len(st1)} states, {sum(len(v) for v in ad1)} edges): exact potential certifies rho = {rho} (span={max(pot1)-min(pot1)})")

    st2, ad2 = V11.build_automaton(use_29=False)
    rho_no29, _, pot2 = V11.solve_max_cycle_mean(st2, ad2)
    assert rho_no29 == Fr(20, 21), f"Expected rho=20/21 without Lemma 2.9(1), got {rho_no29}"
    print(f"  [OK] Without Lemma 2.9(1) ({len(st2)} states, {sum(len(v) for v in ad2)} edges): exact potential certifies rho = {rho_no29}")

    V11.verify_small_seed_exact()
    print(f"  Stage 1 passed in {time.time() - t0:.2f}s.\n")


# ==============================================================================
# STAGE 2: BH2 — Cor. 3.3 Non-Consecutive Gluings, Lemma 2.15 (60 patterns), sg=3
# ==============================================================================
def _build_S5_edges():
    s5_faces = [
        [0, 1, 2, 3, 4],
        [0, 1, 6, 11, 10, 5],
        [1, 2, 7, 13, 12, 6],
        [2, 3, 8, 15, 14, 7],
        [3, 4, 9, 17, 16, 8],
        [4, 0, 5, 19, 18, 9],
    ]
    es = set()
    for fc in s5_faces:
        es.update(V11.face_edges(fc))
    return es


def run_stage2_bh2():
    print("=== STAGE 2 (BH2): COR. 3.3 GLUINGS, LEMMA 2.15 (ALL 60 PATTERNS), & sg=3 ===")
    t0 = time.time()

    # 2a. All non-consecutive pair gluings in all 4 Cor. 3.3 chains
    for ch_seq in [(5, 6, 3, 6, 6), (5, 6, 3, 6, 5), (6, 3, 6, 5, 6), (6, 3, 6, 6, 3, 6)]:
        faces = V11.build_chain_faces(ch_seq)
        es = set()
        for fc in faces:
            es.update(V11.face_edges(fc))
        L = len(faces)
        checked = 0
        for i in range(L):
            for j in range(i + 2, L):
                # Find free outer edges of face i and face j (edges not shared with any other face in chain)
                ecnt = defaultdict(int)
                for fc in faces:
                    for e in V11.face_edges(fc):
                        ecnt[e] += 1
                # Exclude the base edge on f_a (first edge of each face in build_chain)
                fi_free = [e for e in V11.face_edges(faces[i])[1:] if ecnt[e] == 1]
                fj_free = [e for e in V11.face_edges(faces[j])[1:] if ecnt[e] == 1]
                deg = defaultdict(int)
                for u, v in es:
                    deg[u] += 1; deg[v] += 1
                for e1 in fi_free:
                    for e2 in fj_free:
                        # Valid cubic edge gluing: endpoints have deg == 2 in chain
                        if deg[e1[0]] != 2 or deg[e1[1]] != 2 or deg[e2[0]] != 2 or deg[e2[1]] != 2:
                            continue
                        for mp in ({e2[0]: e1[0], e2[1]: e1[1]}, {e2[1]: e1[0], e2[0]: e1[1]}):
                            ges = set()
                            for a, b in es:
                                na, nb = mp.get(a, a), mp.get(b, b)
                                if na != nb:
                                    ges.add((min(na, nb), max(na, nb)))
                            d = V11.has_dyadic_cycle(ges, (4, 8, 16))
                            assert d in (4, 8, 16), f"Cor 3.3 {ch_seq} pair ({i},{j}) gluing failed!"
                            checked += 1
        print(f"  [OK] Cor. 3.3 {str(ch_seq):18s}: all {checked} non-consecutive pair gluings -> 4/8/16-cycle")

    # 2b. Unwritten Lemma 2.15: ALL 60 planar touch patterns (0..3 touches) for |g1| in {3, 5, 6, 7, 9}
    s5_es = _build_S5_edges()
    # Semi-adjacent g1 at spoke (0,5) shares (19,5) and (5,10) with F4, F0; free path Q connects 10 to 19
    # Free outer edges of the other three 6-faces F1, F2, F3 in cyclic order from 10 to 19:
    free_f = {1: (12, 13), 2: (14, 15), 3: (16, 17)}
    total_215 = 0
    for gs in (3, 5, 6, 7, 9):
        q_edges = gs - 2  # edges of Q from 10 to 19
        cnt = 0
        for r in range(0, 4):
            for touched in combinations((1, 2, 3), r):
                rem = q_edges - r
                if rem < r + 1:
                    continue
                def comps(total, parts):
                    if parts == 1:
                        yield (total,)
                        return
                    for x in range(1, total - parts + 2):
                        for rest in comps(total - x, parts - 1):
                            yield (x,) + rest
                for gaps in comps(rem, r + 1):
                    ges = set(s5_es)
                    anchors = [10] + [v for t in touched for v in free_f[t]] + [19]
                    nxt_v = 100
                    valid = True
                    for g_idx, glen in enumerate(gaps):
                        u_a, v_a = anchors[2 * g_idx], anchors[2 * g_idx + 1]
                        if glen == 1:
                            ek = (min(u_a, v_a), max(u_a, v_a))
                            if ek in ges:
                                valid = False; break
                            ges.add(ek)
                        else:
                            prev = u_a
                            for _ in range(glen - 1):
                                ges.add((min(prev, nxt_v), max(prev, nxt_v)))
                                prev = nxt_v; nxt_v += 1
                            ges.add((min(prev, v_a), max(prev, v_a)))
                    if not valid:
                        continue
                    d = V11.has_dyadic_cycle(ges, (4, 8, 16))
                    assert d in (4, 8, 16), f"Lemma 2.15 |g1|={gs} touched={touched} gaps={gaps} failed!"
                    cnt += 1
        total_215 += cnt
    print(f"  [OK] Unwritten Lemma 2.15 (|g1| in {{3,5,6,7,9}}): all {total_215} planar touch patterns -> 4/8/16-cycle in S5 U g1")

    # 2c. sg = 3 adjacency exclusions on f_a: (3, 6, [sg=3], 6) and adjacent sg pairs (3,1)/(3,2)/(3,3)
    es_t = s5_es | set(V11.face_edges([10, 11, 20]))
    assert V11.has_dyadic_cycle(es_t, (4, 8, 16)) == 16
    for v in range(12, 19):
        ges = {(min(v if a == 20 else a, v if b == 20 else b), max(v if a == 20 else a, v if b == 20 else b))
               for a, b in es_t if (v if a == 20 else a) != (v if b == 20 else b)}
        assert V11.has_dyadic_cycle(ges, (4, 8, 16)) in (4, 8, 16)
    for g1_face in ([11, 6, 12], [11, 6, 12, 30, 31]):
        assert V11.has_dyadic_cycle(s5_es | set(V11.face_edges(g1_face)), (4, 8, 16)) == 16
    print(f"  [OK] sg = 3 exclusions: (3,6,[sg=3],6) (disjoint + all 7 IDs) and sg=(3,1)/(3,2)/(3,3) -> 16-cycle in G - e0")
    print(f"  Stage 2 passed in {time.time() - t0:.2f}s.\n")


# ==============================================================================
# STAGE 3: BH3 / E6 — Lemma 2.9(1) Case 1 + Zero-Forced-Chord 561-Pair Audit
# ==============================================================================
def _check_pair_no_chords(args):
    c1_name, c2_name, k_list, excl_c1, is_beta_c1 = args
    P1_raw, F1_raw = VWS.PATCHES_33[c1_name]
    P2_raw, F2_raw = VWS.PATCHES_33[c2_name]

    excl_f1_idx = set()
    if excl_c1 == "5935":
        excl_f1_idx = {2}  # excluded leading 5-face of (5,9,3,5^3) (Lemma 3.11)
    elif excl_c1 == "beta_upper":
        p1_es = {CPD._e(P1_raw[i], P1_raw[i + 1]) for i in range(len(P1_raw) - 1)}
        for fi, cyc in enumerate(F1_raw):
            fes = {CPD._e(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))}
            if not (fes & p1_es):
                excl_f1_idx.add(fi)
    excl_f2_idx = {2} if c2_name == "(5,9,3,5^3)" else set()

    p1_vars = [CPD.parse_patch(P1_raw, F1_raw, reverse=False), CPD.parse_patch(P1_raw, F1_raw, reverse=True)]
    p2_vars = [CPD.parse_patch(P2_raw, F2_raw, reverse=False)]
    p2_rev = CPD.parse_patch(P2_raw, F2_raw, reverse=True)
    if tuple(len(F2_raw[fi]) for fi in p2_rev["outer_f"]) != tuple(len(F2_raw[fi]) for fi in p2_vars[0]["outer_f"]):
        p2_vars.append(p2_rev)

    base_p_len = (len(P1_raw) - 1) + (len(P2_raw) - 1)
    surv = {k: 0 for k in k_list}

    for p1 in p1_vars:
        rev_o1 = p1["outer_v"][::-1]
        rev_f1 = p1["outer_f"][::-1]
        G_len = len(rev_f1)
        s1, t1 = p1["P"][0], p1["P"][-1]
        off = max(max(cyc) for cyc in F1_raw) + 10
        e1_list = list(p1["edges"])
        deg1 = defaultdict(int)
        for u, v in e1_list:
            deg1[u] += 1; deg1[v] += 1
        deg1[t1] += 1

        for p2 in p2_vars:
            c2_v, c2_f = p2["outer_v"], p2["outer_f"]
            q = len(c2_f)
            e2_list = [(u + off, v + off) for (u, v) in p2["edges"]]
            s2, t2 = p2["P"][0] + off, p2["P"][-1] + off
            deg2 = defaultdict(int)
            for u, v in e2_list:
                deg2[u] += 1; deg2[v] += 1
            deg2[s2] += 1

            def test_matching(M):
                if excl_f1_idx and all(rev_f1[i] in excl_f1_idx for i, _ in M):
                    return
                if excl_f2_idx and all(c2_f[j] in excl_f2_idx for _, j in M):
                    return
                if M[0] == (0, 0):
                    return
                parent = {}
                def find(x):
                    while parent.get(x, x) != x:
                        parent[x] = parent.get(parent[x], parent[x])
                        x = parent[x]
                    return x
                def union(a, b):
                    ra, rb = find(a), find(b)
                    if ra != rb:
                        parent[rb] = ra

                glued_e2 = set()
                for i, j in M:
                    u1, v1 = rev_o1[i], rev_o1[i + 1]
                    u2, v2 = c2_v[j] + off, c2_v[j + 1] + off
                    union(u1, u2); union(v1, v2)
                    glued_e2.add(CPD._e(u2, v2))

                es = set()
                for u, v in e1_list:
                    ru, rv = find(u), find(v)
                    if ru == rv or CPD._e(ru, rv) in es:
                        return
                    es.add(CPD._e(ru, rv))
                for u, v in e2_list:
                    if CPD._e(u, v) in glued_e2:
                        continue
                    ru, rv = find(u), find(v)
                    if ru == rv or CPD._e(ru, rv) in es:
                        return
                    es.add(CPD._e(ru, rv))

                deg_ext = defaultdict(int)
                for u, v in es:
                    deg_ext[u] += 1; deg_ext[v] += 1
                rs1, rt1 = find(s1), find(t1)
                rs2, rt2 = find(s2), find(t2)
                for v in (rt1, rs2, rt2, rs1):
                    deg_ext[v] += 1
                if any(d > 3 for d in deg_ext.values()):
                    return

                # Pure 1-cut/2-cut pruning ONLY (ZERO forced chords outside f U c1 U c2!)
                for idx in range(len(M) - 1):
                    i1, j1 = M[idx]
                    i2, j2 = M[idx + 1]
                    if i2 == i1 + 1:
                        continue
                    gap_deg2 = [find(rev_o1[ii]) for ii in range(i1 + 2, i2) if deg_ext[find(rev_o1[ii])] == 2] + \
                               [find(c2_v[jj] + off) for jj in range(j1 + 2, j2) if deg_ext[find(c2_v[jj] + off)] == 2]
                    if len(gap_deg2) == 1:
                        return

                i_first, j_first = M[0]
                i_last, j_last = M[-1]
                b2_deg2 = [find(rev_o1[ii]) for ii in range(1, i_first) if deg_ext[find(rev_o1[ii])] == 2] + \
                          [find(c2_v[jj] + off) for jj in range(1, j_first) if deg_ext[find(c2_v[jj] + off)] == 2]
                b1_deg2 = [find(rev_o1[ii]) for ii in range(i_last + 2, G_len) if deg_ext[find(rev_o1[ii])] == 2] + \
                          [find(c2_v[jj] + off) for jj in range(j_last + 2, q) if deg_ext[find(c2_v[jj] + off)] == 2]

                base_w = [(u, v, 1) for (u, v) in es]
                if CPD.has_dyadic_cycle(base_w, VWS.POW_16) is not None:
                    return

                for k in k_list:
                    if surv[k] > 0:
                        continue
                    rem = k - base_p_len
                    if rem < 2:
                        continue
                    tgt = VWS.POW_16 if k <= 16 else CPD.POW
                    if k == 999:
                        r2_vals = [1] if len(b2_deg2) == 0 else [1, 2, 3, 4, 5, 100]
                        if len(b1_deg2) == 0:
                            r_pairs = [(1, 100)] if len(b2_deg2) > 0 else []
                        else:
                            r_pairs = [(100, r2) for r2 in r2_vals] + [(r1, 100) for r1 in (1, 2, 3, 4, 5)]
                    else:
                        r2_vals = [1] if len(b2_deg2) == 0 else range(1, rem)
                        r_pairs = [(rem - r2, r2) for r2 in r2_vals if rem - r2 >= 1]
                    for r1, r2 in r_pairs:
                        if len(b1_deg2) == 0 and r1 >= 2:
                            continue
                        if len(b2_deg2) == 0 and r2 >= 2:
                            continue
                        if len(b1_deg2) == 1 and r1 == 1:
                            continue
                        if len(b2_deg2) == 1 and r2 == 1:
                            continue
                        if r1 == 1 and CPD._e(rt1, rs2) in es:
                            continue
                        if r2 == 1 and CPD._e(rt2, rs1) in es:
                            continue
                        w_edges = base_w + [(rt1, rs2, r1), (rt2, rs1, r2)]
                        if CPD.has_dyadic_cycle(w_edges, tgt) is not None:
                            continue
                        surv[k] += 1
                        break

            def dfs(i_min, j_min, cur, used_pairs, pi, pj):
                if cur:
                    test_matching(cur)
                for i in range(i_min, G_len - 1):
                    f1 = rev_f1[i]
                    u1, v1 = rev_o1[i], rev_o1[i + 1]
                    for j in range(j_min, q - 1):
                        if pi is not None and ((i == pi + 1) != (j == pj + 1)):
                            continue
                        if (i == 0) != (j == 0):
                            continue
                        f2 = c2_f[j]
                        if (f1, f2) in used_pairs:
                            continue
                        u2, v2 = c2_v[j] + off, c2_v[j + 1] + off
                        if deg1[u1] + deg2[u2] - 1 > 3 or deg1[v1] + deg2[v2] - 1 > 3:
                            continue
                        cur.append((i, j))
                        used_pairs.add((f1, f2))
                        dfs(i + 1, j + 1, cur, used_pairs, i, j)
                        used_pairs.remove((f1, f2))
                        cur.pop()

            dfs(0, 0, [], set(), None, None)

    return c1_name, c2_name, {k: v for k, v in surv.items() if v > 0}


def run_stage3_bh3():
    print("=== STAGE 3 (BH3 / E6): LEMMA 2.9(1) CASE 1 & 561-PAIR ZERO-CHORD DISJOINTNESS ===")
    t0 = time.time()

    # 3a. Lemma 2.9(1) Case 1 (p_3^2 typo audit)
    s_faces = [[0, 1, 2], [0, 3, 6, 7, 4, 1], [1, 4, 8, 9, 5, 2], [2, 5, 10, 11, 3, 0]]
    s_es = set()
    for fc in s_faces:
        s_es.update(V11.face_edges(fc))
    f1s = [11, 3, 6, 12, 13]
    f2s_j2 = [8, 9, 14, 15, 16, 17]
    es_disj = s_es | set(V11.face_edges(f1s)) | set(V11.face_edges(f2s_j2))
    assert V11.has_dyadic_cycle(es_disj, (4, 8, 16)) == 16
    for (u2, v2) in [(14, 15), (15, 16), (16, 17)]:
        for mp in ({u2: 12, v2: 13}, {v2: 12, u2: 13}):
            ges = {(min(mp.get(a, a), mp.get(b, b)), max(mp.get(a, a), mp.get(b, b)))
                   for a, b in es_disj if mp.get(a, a) != mp.get(b, b)}
            assert V11.has_dyadic_cycle(ges, (4, 8, 16)) in (4, 8, 16)
    f2s_j1 = [6, 7, 14, 15, 16, 12]
    assert V11.has_dyadic_cycle(s_es | set(V11.face_edges(f1s)) | set(V11.face_edges(f2s_j1)), (4, 8, 16)) == 16
    print("  [OK] Lemma 2.9(1) Case 1: j=1, j=2 disjoint, and all 6 gluings -> 4/8/16-cycle in S U f1* U f2*")

    # 3b. Zero-forced-chord cluster-pair disjointness across all 561 pairs
    sp_list = VWS.SP_BASE
    tasks_sp = []
    for i, c1 in enumerate(sp_list):
        for j in range(i, len(sp_list)):
            c2 = sp_list[j]
            if c1 == "(6,3,6)" and c2 == "(6,3,6)":
                continue
            if c2 == "(5,9,3,5^3)" and c1 != "(5,9,3,5^3)":
                tasks_sp.append((c2, c1, (9, 10, 17, 18, 19, 999), "5935", False))
            else:
                excl = "5935" if c1 == "(5,9,3,5^3)" else None
                tasks_sp.append((c1, c2, (9, 10, 17, 18, 19, 999), excl, False))

    sf_list = sorted(CPD.SF_PATCHES.keys())
    tasks_sf = []
    for c1 in ("(3,6)", "(3,6,5)"):
        for c2 in sf_list:
            if c1 == "(3,6,5)" and c2 == "(3,6)":
                continue
            tasks_sf.append((c1, c2, (9, 10, 17, 18), None, False))

    tasks_beta = [(b, c2, (9, 10, 17, 18, 19, 999), "beta_upper", True)
                  for b in sorted(VWS.BETA_NAMES) for c2 in VWS.ALL_33]

    workers = min(os.cpu_count() or 1, 12)
    with ProcessPoolExecutor(max_workers=workers) as ex:
        res_sp = list(ex.map(_check_pair_no_chords, tasks_sp, chunksize=8))
        res_sf = list(ex.map(_check_pair_no_chords, tasks_sf, chunksize=8))
        res_beta = list(ex.map(_check_pair_no_chords, tasks_beta, chunksize=8))

    bad_sp = [r for r in res_sp if r[2]]
    bad_sf = [r for r in res_sf if r[2]]
    bad_beta = [r for r in res_beta if r[2]]
    assert not bad_sp, f"S_P x S_P survivors: {bad_sp}"
    assert not bad_sf, f"(3,6)/(3,6,5) x S_F survivors: {bad_sf}"
    assert not bad_beta, f"BETA x ALL_33 survivors: {bad_beta}"
    print(f"  [OK] Lemma 3.4(3) S_P x S_P ({len(tasks_sp)} pairs, zero chords): 0 survivors")
    print(f"  [OK] Lemma 3.4(2) (3,6)/(3,6,5) x S_F at k in {{9,10,17,18}} ({len(tasks_sf)} pairs, zero chords): 0 survivors")
    print(f"  [OK] Lemma 3.4(4) BETA chains x ALL_33 ({len(tasks_beta)} pairs, zero chords): 0 survivors")

    # 3c. Shared non-f face check: every 6-face in SF_PATCHES touches a 3-face
    for nm in sf_list:
        p = CPD.parse_patch(*CPD.SF_PATCHES[nm])
        for fi, sz in enumerate(p["face_sizes"]):
            if sz == 6:
                assert any(p["face_sizes"][nb] == 3 for nb in p["face_adj"][fi]), f"6-face without 3-face in {nm}"
    print(f"  [OK] Shared non-f faces: all 6-faces in all {len(sf_list)} SF_PATCHES touch a 3-face")
    print(f"  Stage 3 passed in {time.time() - t0:.2f}s.\n")


# ==============================================================================
# STAGE 4: BH4 — Complete STD-Mode §5 ILP Closure (55/55 values, zero PSEUDO_M)
# ==============================================================================
def run_stage4_bh4():
    print("=== STAGE 4 (BH4): STD-MODE HK §5 ILP CLOSURE (ALL 55 VALUES k in [14,71]) ===")
    t0 = time.time()
    E.USE_PSEUDO = False
    D = TSS.build_D_sets((17, 18))
    R0 = TSS.build_R0_sets(D, (17, 18))
    ks = [k for k in range(14, 72) if k not in (16, 32, 64)]
    worst = {}
    for k in ks:
        if k in (17, 18):
            ctx = TSS._build_k_context(k, D[k], R0[k])
            val, _ = TSS._run_one_ctx(k, ctx, e=None, om_e=None)
        else:
            val, _ = E.solve(k)
        chs = 4 - k + val
        assert chs <= 1e-9, f"STD ILP positive at k={k}: ch*={chs}"
        if k in (14, 15, 17, 18, 19, 20, 33, 71):
            worst[k] = round(chs, 4)
    print(f"  [OK] All {len(ks)}/55 STD §5 ILPs closed <= 0 (zero PSEUDO_M): sample ch* = {worst}")
    print(f"  Stage 4 passed in {time.time() - t0:.2f}s.\n")


# ==============================================================================
# STAGE 5: BH1 & BH5 — Exact discharge_v11 Parity & Adversarial Real Graphs
# ==============================================================================
def discharge_v11(g, fa, fb):
    """Exact HK Rules (1)-(15) under Virtual-11 (s_tilde = 11 on {fa, fb}, true ch = 4 - |f|)."""
    true_S = g.size
    S = [11 if f in (fa, fb) else true_S[f] for f in range(g.nf)]
    ch = [Fr(4 - true_S[f]) for f in range(g.nf)]
    unc = []

    def send(a, b, x):
        ch[a] -= x; ch[b] += x

    def is3at(v):
        return any(S[f] == 3 for f in g.inc[v])

    for f in range(g.nf):
        if S[f] == 3:
            nb = [x for x, _ in g.across(f)]
            sz = sorted(S[x] for x in nb)
            if all(s >= 11 for s in sz) or (sz[0] == 10 and sz[1] == 10 and sz[2] >= 10):
                for x in nb: send(f, x, Fr(1, 3))
            elif sz[0] == 10 and sz[1] >= 11:
                for x in nb: send(f, x, Fr(1, 5) if S[x] == 10 else Fr(2, 5))
            elif sz[0] == 9 and sz[1] >= 11:
                for x in nb:
                    if S[x] >= 11: send(f, x, Fr(1, 2))
            elif sz[0] == 5 and sz[1] >= 10:
                f1 = next(x for x in nb if S[x] == 5)
                others = [x for x in nb if x != f1]
                gs = [h for h in g.nbr[f1] if S[h] == 3 and h != f]
                if not gs:
                    for x in others: send(f, x, Fr(1, 2))
                else:
                    if len(gs) > 1:
                        unc.append(("rule4_3tris", f))
                    gg = gs[0]
                    d2 = not (g.verts[others[0]] & g.verts[gg])
                    d3 = not (g.verts[others[1]] & g.verts[gg])
                    if d2 and not d3:
                        send(f, others[0], Fr(5, 6)); send(f, others[1], Fr(1, 6))
                    elif d3 and not d2:
                        send(f, others[1], Fr(5, 6)); send(f, others[0], Fr(1, 6))
                    else:
                        unc.append(("rule4b_anomaly", f))
            elif sz[0] == 5 and sz[1] == 9 and sz[2] >= 11:
                f1 = next(x for x in nb if S[x] == 5)
                f2 = next(x for x in nb if S[x] == 9)
                f3 = next(x for x in nb if S[x] >= 11)
                gg = [h for h in g.nbr[f1] if S[h] == 3 and h != f and h in g.nbr[f2]]
                if gg: send(f, f3, Fr(1))
                else: send(f, f2, Fr(1, 6)); send(f, f3, Fr(5, 6))
            elif sz[0] == 6 and sz[1] >= 9:
                f1 = next(x for x in nb if S[x] == 6)
                o = [x for x in nb if x != f1]
                osz = sorted(S[x] for x in o)
                if osz[0] == 9 and osz[1] >= 11:
                    for x in o: send(f, x, Fr(1, 6) if S[x] == 9 else Fr(5, 6))
                elif osz[0] >= 10:
                    for x in o: send(f, x, Fr(1, 2))
                else:
                    unc.append(("3_6_bad", f))
            elif sz == [6, 6, 9] or (sz[0] == 6 and sz[1] == 6 and sz[2] >= 10):
                f1 = next(x for x in nb if S[x] >= 9)
                if S[f1] >= 10:
                    send(f, f1, Fr(4, 3))
                else:
                    send(f, f1, Fr(2, 3))
                    v = next(v for v in g.faces[f] if f1 not in g.inc[v])
                    u = next(w for w in g.rot[v] if w not in g.verts[f])
                    gf = next(h for h in g.inc[u] if h not in g.inc[v])
                    if S[gf] >= 7:
                        send(f, gf, Fr(2, 3))
            elif sz == [6, 6, 6]:
                for v in g.faces[f]:
                    u = next(w for w in g.rot[v] if w not in g.verts[f])
                    gf = next(h for h in g.inc[u] if h not in g.inc[v])
                    if S[gf] >= 9:
                        send(f, gf, Fr(1))
            else:
                unc.append(("3_unhandled", f, sz))
        elif S[f] == 5:
            nb = [x for x, _ in g.across(f)]
            if any(S[x] == 3 for x in nb):
                continue
            ge7 = [x for x in nb if S[x] >= 7]
            if len(ge7) >= 2:
                for x in ge7: send(f, x, Fr(1, 3))
            elif len(ge7) == 1 and sorted(S[x] for x in nb)[:4] == [6, 6, 6, 6] and S[ge7[0]] >= 10:
                send(f, ge7[0], Fr(2, 3))
            elif all(S[x] == 6 for x in nb):
                for v in g.faces[f]:
                    u = next(w for w in g.rot[v] if w not in g.verts[f])
                    gf = next(h for h in g.inc[u] if h not in g.inc[v])
                    if S[gf] >= 10:
                        send(f, gf, Fr(1, 6))

    for v in range(g.n):
        fs = list(g.inc[v])
        ss = sorted(S[f] for f in fs)
        if ss[0] == 3 and ss[1] >= 9 and ss[2] >= 9:
            for f in fs:
                if S[f] >= 9: ch[f] += Fr(1, 2)
        elif ss[0] == 3 and ss[1] == 6 and ss[2] >= 9:
            for f in fs:
                if S[f] == 6: ch[f] += Fr(1, 3)
                elif S[f] >= 9: ch[f] += Fr(2, 3)
        elif ss[0] == 3 and ss[1] == 5 and ss[2] >= 9:
            f5 = next(f for f in fs if S[f] == 5)
            fb_ = next(f for f in fs if S[f] >= 9)
            n3 = sum(1 for h in g.nbr[f5] if S[h] == 3)
            if n3 >= 2 and all(is3at(w) for w in g.rot[v]):
                ch[fb_] += Fr(2, 3); ch[f5] += Fr(1, 3)
            else:
                ch[fb_] += Fr(1)
        else:
            for f in fs: ch[f] += Fr(1, 3)
    return ch, unc, S


def _eval_automaton_seed(g, seed_f, S):
    across = g.across(seed_f)
    k = len(across)
    nbrs = [h for h, _ in across]
    classes = []
    for i, h in enumerate(nbrs):
        sh = S[h]
        if sh >= 11:
            classes.append("11")
        elif sh == 5:
            nbs_h = [x for x, _ in g.across(h)]
            off_3 = any(S[x] == 3 and x != nbrs[(i - 1) % k] and x != nbrs[(i + 1) % k] for x in nbs_h)
            if off_3:
                classes.append("5e")
            elif sorted(S[x] for x in nbs_h)[:4] == [6, 6, 6, 6] and max(S[x] for x in nbs_h) >= 10:
                classes.append("5b")
            else:
                classes.append("5")
        else:
            classes.append(str(sh))
    if any(c in ("4", "8") for c in classes):
        return None
    sgs = []
    for i in range(k):
        v = across[i][1][0]
        h_prev, h_cur = nbrs[(i - 1) % k], nbrs[i]
        sg = 0
        if S[h_prev] == 6 and S[h_cur] == 6:
            w = next(x for x in g.rot[v] if x not in g.verts[seed_f])
            gs = [x for x in g.inc[w] if x not in (h_prev, h_cur)]
            if len(gs) == 1:
                gf = gs[0]
                if S[gf] == 3:
                    gsz = sorted(S[x] for x, _ in g.across(gf))
                    if gsz == [6, 6, 6]: sg = 1
                    elif gsz == [6, 6, 9]: sg = 2
                elif S[gf] == 5 and all(S[x] == 6 for x, _ in g.across(gf)):
                    sg = 3
        sgs.append(sg)
    tot = Fr(4 - k)
    for i in range(k):
        tot += V11.unit_charge_v11(classes[(i - 2) % k], classes[(i - 1) % k], classes[i],
                                   classes[(i + 1) % k], classes[(i + 2) % k], sgs[i])
    return tot


def _dodecahedron():
    rot = [[] for _ in range(20)]
    for i in range(5):
        rot[i] = [(i + 1) % 5, 5 + i, (i - 1) % 5]
        rot[5 + i] = [i, 10 + i, 10 + (i - 1) % 5]
        rot[10 + i] = [5 + i, 5 + (i + 1) % 5, 15 + i]
        rot[15 + i] = [10 + i, 15 + (i + 1) % 5, 15 + (i - 1) % 5]
    return rot


def _truncate_all(rot):
    n = len(rot)
    new_rot = [[] for _ in range(3 * n)]
    for v in range(n):
        for k in range(3):
            u = rot[v][k]
            ku = rot[u].index(v)
            new_rot[3 * v + k] = [3 * u + ku, 3 * v + (k - 1) % 3, 3 * v + (k + 1) % 3]
    g = G(new_rot)
    if g.n - (3 * g.n // 2) + g.nf != 2:
        for v in range(n):
            for k in range(3):
                u = rot[v][k]
                ku = rot[u].index(v)
                new_rot[3 * v + k] = [3 * u + ku, 3 * v + (k + 1) % 3, 3 * v + (k - 1) % 3]
    return new_rot


def _build_c60():
    phi = (1 + math.sqrt(5)) / 2
    ico = []
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            ico.append((0.0, s1 * 1.0, s2 * phi))
            ico.append((s1 * 1.0, s2 * phi, 0.0))
            ico.append((s2 * phi, 0.0, s1 * 1.0))
    ico_adj = [[j for j in range(12) if i != j and abs(sum((ico[i][c] - ico[j][c]) ** 2 for c in range(3)) - 4.0) < 1e-6]
               for i in range(12)]
    def sort_ccw(pt, nbr_pts, nbr_ids):
        L = math.sqrt(sum(c * c for c in pt))
        nv = tuple(c / L for c in pt)
        ref = (1.0, 0.0, 0.0) if abs(nv[0]) < 0.8 else (0.0, 1.0, 0.0)
        e1 = (ref[1]*nv[2] - ref[2]*nv[1], ref[2]*nv[0] - ref[0]*nv[2], ref[0]*nv[1] - ref[1]*nv[0])
        l1 = math.sqrt(sum(c * c for c in e1))
        e1 = tuple(c / l1 for c in e1)
        e2 = (nv[1]*e1[2] - nv[2]*e1[1], nv[2]*e1[0] - nv[0]*e1[2], nv[0]*e1[1] - nv[1]*e1[0])
        angs = sorted((math.atan2(sum((p[c] - pt[c]) * e2[c] for c in range(3)),
                                  sum((p[c] - pt[c]) * e1[c] for c in range(3))), nid)
                      for p, nid in zip(nbr_pts, nbr_ids))
        return [nid for _, nid in angs]
    pts, idx_of = [], {}
    for i in range(12):
        ico_adj[i] = sort_ccw(ico[i], [ico[j] for j in ico_adj[i]], ico_adj[i])
        for j in ico_adj[i]:
            idx_of[(i, j)] = len(pts)
            pts.append(tuple((2 * ico[i][c] + ico[j][c]) / 3.0 for c in range(3)))
    rot = [[] for _ in range(60)]
    for i in range(12):
        nbrs = ico_adj[i]
        for k, j in enumerate(nbrs):
            v = idx_of[(i, j)]
            nbs = [idx_of[(j, i)], idx_of[(i, nbrs[(k - 1) % 5])], idx_of[(i, nbrs[(k + 1) % 5])]]
            rot[v] = sort_ccw(pts[v], [pts[u] for u in nbs], nbs)
    return rot


def _split_face_chord(rot, f_idx, i, j):
    g = G(rot)
    fd = g.fdarts[f_idx]
    (a1, b1), (c1, d1) = fd[i], fd[j]
    if len({a1, b1, c1, d1}) < 4:
        return None
    n = len(rot)
    q = [list(r) for r in rot] + [[0, 0, 0], [0, 0, 0]]
    x, y = n, n + 1
    q[a1][q[a1].index(b1)] = x; q[b1][q[b1].index(a1)] = x
    q[c1][q[c1].index(d1)] = y; q[d1][q[d1].index(c1)] = y
    q[x] = [a1, b1, y]; q[y] = [c1, d1, x]
    g2 = G(q)
    if g2.n - (3 * g2.n // 2) + g2.nf != 2:
        q[x] = [a1, y, b1]; q[y] = [c1, x, d1]
        g2 = G(q)
        if g2.n - (3 * g2.n // 2) + g2.nf != 2:
            return None
    pc = defaultdict(int)
    for f in range(g2.nf):
        for nb, _ in g2.across(f):
            if f == nb: return None
            pc[(min(f, nb), max(f, nb))] += 1
    return q if all(c == 2 for c in pc.values()) else None


def run_stage5_bh1_bh5():
    print("=== STAGE 5 (BH1 / BH5): discharge_v11 PARITY & ADVERSARIAL REAL GRAPHS ===")
    t0 = time.time()
    rng = random.Random(20261125)
    dod = _dodecahedron()
    td = _truncate_all(dod)
    c60 = _build_c60()
    c60_4 = _split_face_chord(c60, next(f for f in range(G(c60).nf) if G(c60).size[f] == 6), 0, 2)
    td_4 = _split_face_chord(td, next(f for f in range(G(td).nf) if G(td).size[f] == 10), 0, 2)
    graphs = [("dodecahedron", dod), ("truncated_dod_60v", td), ("C60", c60),
              ("C60_4face_e0", c60_4), ("trunc_dod_4face_e0", td_4)]

    # Plus 60 random 3-connected cubic planar graphs via face-splits & truncations
    for idx in range(60):
        cur = dod
        for _ in range(rng.randint(1, 8)):
            g_cur = G(cur)
            if g_cur.n >= 44:
                break
            cands = [f for f in range(g_cur.nf) if g_cur.size[f] >= 4]
            f = rng.choice(cands)
            L = g_cur.size[f]
            i, j = sorted(rng.sample(range(L), 2))
            nxt = _split_face_chord(cur, f, i, j)
            if nxt is not None:
                cur = nxt
        graphs.append((f"rand_{idx}", cur))

    edges_checked = 0
    parity_checked = 0
    ns_pos_verified = 0
    for gname, rot in graphs:
        g = G(rot)
        assert g.n - (3 * g.n // 2) + g.nf == 2
        seen, edge_pairs, all_edges = set(), [], []
        for f in range(g.nf):
            for nb, (u, v) in g.across(f):
                ek = (min(u, v), max(u, v))
                if ek not in seen:
                    seen.add(ek)
                    all_edges.append((ek[0], ek[1], 1))
                    edge_pairs.append((ek, f, nb))
        if gname.startswith("rand_") and len(edge_pairs) > 15:
            edge_pairs = rng.sample(edge_pairs, 15)
        for ek, fa, fb in edge_pairs:
            edges_checked += 1
            ch, unc, S = discharge_v11(g, fa, fb)
            assert sum(ch) == 8, f"Conservation failed on {gname}"
            assert not any(u[0] == "rule4b_anomaly" for u in unc), f"Rule 4b anomaly on {gname}"
            e_minus = [(u, v, 1) for (u, v, _) in all_edges if (u, v) != ek]
            # Parity check vs unit_charge_v11 (BH1)
            for sf in (fa, fb):
                est = _eval_automaton_seed(g, sf, S)
                if est is not None:
                    parity_checked += 1
                    assert ch[sf] <= est, f"BH1 discrepancy on {gname}: {ch[sf]} > {est}"
            # Seed bound & non-seed ch* <= 0 counterexample check (BH5)
            need_dyadic = (ch[fa] > Fr(4) - Fr(g.size[fa], 18) or ch[fb] > Fr(4) - Fr(g.size[fb], 18)
                           or any(ch[f] > 0 for f in range(g.nf) if f not in (fa, fb)) or bool(unc))
            if need_dyadic:
                d = CPD.has_dyadic_cycle(e_minus, frozenset({4, 8, 16}))
                if d is None and g.n >= 32:
                    d = CPD.has_dyadic_cycle(e_minus, frozenset({32}))
                assert d is not None, f"BH5 COUNTEREXAMPLE on {gname} e0={ek}!"
                ns_pos_verified += sum(1 for f in range(g.nf) if f not in (fa, fb) and ch[f] > 0)

    print(f"  [OK] {len(graphs)} graphs, {edges_checked} seed edges, {parity_checked} automaton parity checks: 0 discrepancies")
    print(f"  [OK] {ns_pos_verified} positive non-seed occurrences -> 100% had verified dyadic cycles in G - e0 (0 counterexamples)")
    print(f"  Stage 5 passed in {time.time() - t0:.2f}s.\n")


if __name__ == "__main__":
    t_all = time.time()
    run_stage1_lemma3()
    run_stage2_bh2()
    run_stage3_bh3()
    run_stage4_bh4()
    run_stage5_bh1_bh5()
    print(f"ALL 5 UNIVERSAL VIRTUAL-11 VERIFICATION STAGES PASSED IN {time.time() - t_all:.2f}s!")

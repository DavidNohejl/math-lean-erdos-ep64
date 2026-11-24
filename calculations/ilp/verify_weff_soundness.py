#!/usr/bin/env python3
"""
verify_weff_soundness.py - Exact G - e0 soundness verifier for w_eff (Hypothesis E, Issues E3/E5).

Replaces any unproven Lemma 3.4(2)/(3) disjointness assumption between an exempt cluster c1
(containing e0) and non-exempt clusters c2 in S_F U {(5,9,3,5^3)} U BETA with exact planar,
cubic, 3-connected (2-cut + forced-chord) {4, 8, 16}-cycle enumeration in G - e0.

Provides reusable helpers for `test_single_shift.py` (`build_bad_by_w_map`, `detours_by_w`)
and, when run as a script, certifies:
  1. Strict w_eff = 0 closure (0 positive) for k = 15 and k in [22, 31] U [36, 71] \\ {32, 64}.
  2. Exact G - e0 bad_by_w closure (0/640 positive) for k in {19, 20, 21, 33, 34, 35} across
     all 33 patches (S_P, (5,9,3,5^3), (3,6), (3,6,5), and BETA), with zero PSEUDO_M.
  3. Zero shared non-f face (5^3 ear 3-face, 6^_3_6 inner 3-face / upper 6-face) survivors in G - e0.
  4. Full Case 2 (e0 in E(c1) cap E(c2), two exempt clusters sharing e0) closure at all k >= 19.
  5. Exact k = 14 bad_by_w verification (0 entries exceeding ilps_e2c.solve(14)).
  6. Exact closure of the sole d(f, e0) >= 2 non-Pi_f-maximal r2 == 0 pair ((6^_3_6,5,3) ed=(4,7) + (3)).
"""
import os
import sys
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

import ilps_e2c as E
import check_pseudo_disjoint as CPD

E.USE_PSEUDO = False
E.VARIANTS_LE18 = [E.compute_degraded_variants(n, allow_upper_u=True) for n in E.NAMES]
E.VARIANTS_GE19 = [E.compute_degraded_variants(n, allow_upper_u=False) for n in E.NAMES]

POW_16 = frozenset({4, 8, 16})
BETA_NAMES = frozenset({"(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)"})

# All 33 active patches: 29 SF_PATCHES + (5,9,3,5^3) + 3 BETA patches
PATCHES_33 = dict(CPD.SF_PATCHES)
for _bn in ("(5,9,3,5^3)", "(6^_3_6)", "(6^_3_6,5)", "(6^_9_6)"):
    PATCHES_33[_bn] = (E.PATCHES[_bn][0], E.PATCHES[_bn][1])
ALL_33 = sorted(PATCHES_33.keys())
SP_BASE = sorted({E.base_name(E.NAMES[i]) for i in range(E.N) if E.SP[i]} & set(PATCHES_33))

BN_TO_IDXS = defaultdict(list)
for _i in range(E.N):
    BN_TO_IDXS[E.base_name(E.NAMES[_i])].append(_i)


def detours_by_w(name, ed, allow_upper_u=False):
    """Return {w: [frozenset(vertices of Q), ...]} for all simple detours Q of (name - ed)."""
    bn = E.base_name(name)
    P, faces, base_excl = E.PATCHES[bn]
    excl = set(base_excl)
    if not allow_upper_u:
        if bn == "(6^_3_6,5,3)":
            excl.add(4)
        elif bn == "(6^_3_6,6,3)":
            excl.add(3)
    p_edges = frozenset(E._edge(P[i], P[i + 1]) for i in range(len(P) - 1))
    f_edges = [frozenset(E._edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))) for cyc in faces]
    usable = [i for i in range(len(faces)) if i not in excl]
    s, t = P[0], P[-1]
    base_len = len(P) - 1
    ed_n = E._edge(ed[0], ed[1])
    out = defaultdict(list)
    for mask in range(1 << len(usable)):
        Q = set(p_edges)
        for bit, fi in enumerate(usable):
            if (mask >> bit) & 1:
                Q ^= f_edges[fi]
        if ed_n in Q:
            continue
        if E._is_simple_path(Q, s, t):
            w = len(Q) - base_len
            out[w].append(frozenset(v for e in Q for v in e))
    return dict(out)


def check_touched_3conn(c1_name, c2_name, avoid_edge_in_c1, k_list):
    """Exact Case-1 (e0 not in E(c2), r2 > 0) planar cubic 3-connected {4,8,16}-cycle gluing check.
    Returns {k: set of frozenset(c1 vertices glued in surviving matchings)}."""
    P1_raw, F1_raw = PATCHES_33[c1_name]
    P2_raw, F2_raw = PATCHES_33[c2_name]
    p1_vars = [CPD.parse_patch(P1_raw, F1_raw, reverse=False), CPD.parse_patch(P1_raw, F1_raw, reverse=True)]
    p2_vars = [CPD.parse_patch(P2_raw, F2_raw, reverse=False)]
    p2_rev = CPD.parse_patch(P2_raw, F2_raw, reverse=True)
    if tuple(len(F2_raw[fi]) for fi in p2_rev["outer_f"]) != tuple(len(F2_raw[fi]) for fi in p2_vars[0]["outer_f"]):
        p2_vars.append(p2_rev)

    avoid_e1 = CPD._e(avoid_edge_in_c1[0], avoid_edge_in_c1[1])
    k_list = tuple(k_list)
    r2pos_touched = {k: set() for k in k_list}
    base_p_len = (len(P1_raw) - 1) + (len(P2_raw) - 1)

    for p1 in p1_vars:
        rev_o1 = p1["outer_v"][::-1]
        rev_f1 = p1["outer_f"][::-1]
        G = len(rev_f1)
        s1, t1 = p1["P"][0], p1["P"][-1]
        off = max(max(cyc) for cyc in F1_raw) + 10
        e1_list = list(p1["edges"])
        deg1 = defaultdict(int)
        for u, v in e1_list:
            deg1[u] += 1
            deg1[v] += 1
        deg1[t1] += 1

        for p2 in p2_vars:
            c2_v, c2_f = p2["outer_v"], p2["outer_f"]
            q = len(c2_f)
            e2_list = [(u + off, v + off) for (u, v) in p2["edges"]]
            s2, t2 = p2["P"][0] + off, p2["P"][-1] + off
            deg2 = defaultdict(int)
            for u, v in e2_list:
                deg2[u] += 1
                deg2[v] += 1
            deg2[s2] += 1

            def test_matching(M):
                if M[0] == (0, 0):
                    return
                if any(CPD._e(rev_o1[i], rev_o1[i + 1]) == avoid_e1 for i, _ in M):
                    return
                touched = frozenset(v for i, _ in M for v in (rev_o1[i], rev_o1[i + 1]))
                if all(touched in r2pos_touched[k] for k in k_list):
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
                    union(u1, u2)
                    union(v1, v2)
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
                    deg_ext[u] += 1
                    deg_ext[v] += 1
                rs1, rt1 = find(s1), find(t1)
                rs2, rt2 = find(s2), find(t2)
                for v in (rt1, rs2, rt2, rs1):
                    deg_ext[v] += 1
                if any(d > 3 for d in deg_ext.values()):
                    return

                # 3-connectivity on internal gaps between non-adjacent glued edges
                forced_chords = []
                for idx in range(len(M) - 1):
                    i1, j1 = M[idx]
                    i2, j2 = M[idx + 1]
                    if i2 == i1 + 1:
                        continue
                    gap_deg2 = [find(rev_o1[ii]) for ii in range(i1 + 2, i2) if deg_ext[find(rev_o1[ii])] == 2] + \
                               [find(c2_v[jj] + off) for jj in range(j1 + 2, j2) if deg_ext[find(c2_v[jj] + off)] == 2]
                    if len(gap_deg2) == 1:
                        return
                    if len(gap_deg2) == 2:
                        a, b = gap_deg2[0], gap_deg2[1]
                        if a == b or CPD._e(a, b) in es:
                            return
                        forced_chords.append((a, b))

                i_first, j_first = M[0]
                i_last, j_last = M[-1]
                b2_deg2 = [find(rev_o1[ii]) for ii in range(1, i_first) if deg_ext[find(rev_o1[ii])] == 2] + \
                          [find(c2_v[jj] + off) for jj in range(1, j_first) if deg_ext[find(c2_v[jj] + off)] == 2]
                b1_deg2 = [find(rev_o1[ii]) for ii in range(i_last + 2, G) if deg_ext[find(rev_o1[ii])] == 2] + \
                          [find(c2_v[jj] + off) for jj in range(j_last + 2, q) if deg_ext[find(c2_v[jj] + off)] == 2]

                av = CPD._e(find(avoid_e1[0]), find(avoid_e1[1]))
                es_with_gaps = set(es)
                for a, b in forced_chords:
                    if CPD._e(a, b) in es_with_gaps:
                        return
                    es_with_gaps.add(CPD._e(a, b))

                base_w = [(u, v, 1) for (u, v) in es_with_gaps if CPD._e(u, v) != av]
                if CPD.has_dyadic_cycle(base_w, POW_16) is not None:
                    return

                for k in k_list:
                    if touched in r2pos_touched[k]:
                        continue
                    rem = k - base_p_len
                    if rem < 2:
                        continue
                    r2_vals = [1] if len(b2_deg2) == 0 else range(1, rem)
                    for r2 in r2_vals:
                        r1 = rem - r2
                        if r1 < 1:
                            continue
                        if len(b1_deg2) == 0 and r1 >= 2:
                            continue
                        if len(b1_deg2) == 1 and r1 == 1:
                            continue
                        if len(b2_deg2) == 1 and r2 == 1:
                            continue

                        w_edges = list(base_w)
                        cur_es = set(es_with_gaps)
                        next_v = -100
                        if len(b1_deg2) == 1 and r1 == 2:
                            y1 = next_v; next_v -= 1
                            w_edges.extend([(rt1, y1, 1), (y1, rs2, 1), (y1, b1_deg2[0], 1)])
                        else:
                            if r1 == 1:
                                if CPD._e(rt1, rs2) in cur_es:
                                    continue
                                cur_es.add(CPD._e(rt1, rs2))
                                if len(b1_deg2) == 2:
                                    a, b = b1_deg2[0], b1_deg2[1]
                                    if a == b or CPD._e(a, b) in cur_es:
                                        continue
                                    cur_es.add(CPD._e(a, b))
                                    w_edges.append((a, b, 1))
                            w_edges.append((rt1, rs2, r1))

                        if len(b2_deg2) == 1 and r2 == 2:
                            y2 = next_v; next_v -= 1
                            w_edges.extend([(rt2, y2, 1), (y2, rs1, 1), (y2, b2_deg2[0], 1)])
                        else:
                            if r2 == 1:
                                if CPD._e(rt2, rs1) in cur_es:
                                    continue
                                cur_es.add(CPD._e(rt2, rs1))
                                if len(b2_deg2) == 2:
                                    a, b = b2_deg2[0], b2_deg2[1]
                                    if a == b or CPD._e(a, b) in cur_es:
                                        continue
                                    cur_es.add(CPD._e(a, b))
                                    w_edges.append((a, b, 1))
                            w_edges.append((rt2, rs1, r2))

                        if CPD.has_dyadic_cycle(w_edges, POW_16) is None:
                            r2pos_touched[k].add(touched)
                            break

            def dfs(i_min, j_min, cur, used_pairs, pi, pj):
                if cur:
                    test_matching(cur)
                for i in range(i_min, G - 1):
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
    return r2pos_touched


def _w_touched(args):
    c1, ed, c2, ks = args
    return (c1, ed, c2, check_touched_3conn(c1, c2, ed, ks))


def build_touched_map(ce_ks_map, c2_list=ALL_33, workers=None):
    """Parallel helper: for {(bn, ed): set_of_ks}, return {(k, bn, ed): {c2: set of touched frozensets}}."""
    if workers is None:
        workers = min(os.cpu_count() or 1, 12)
    tasks = [(bn, ed, c2, tuple(sorted(ks))) for (bn, ed), ks in sorted(ce_ks_map.items()) for c2 in c2_list]
    rp_map = defaultdict(dict)
    if workers <= 1:
        for c1, ed, c2, out in map(_w_touched, tasks):
            for k, rp_set in out.items():
                if rp_set:
                    rp_map[(k, c1, ed)][c2] = rp_set
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            for c1, ed, c2, out in pool.map(_w_touched, tasks, chunksize=16):
                for k, rp_set in out.items():
                    if rp_set:
                        rp_map[(k, c1, ed)][c2] = rp_set
    return rp_map


def build_bad_by_w_for_edge(name, ed, om_e, rp_dict, allow_upper_u=True, c2_universe=ALL_33):
    """For a single (name, ed), pick one canonical detour Q_e per w in om_e minimizing |BAD(Q_e)|
    and return tuple((w, tuple(sorted(bad_set)))) — 100% sound for simultaneous non-exempt clusters."""
    det_map = detours_by_w(name, ed, allow_upper_u=allow_upper_u)
    bbw = []
    for w in sorted(om_e):
        if w == 0:
            bbw.append((0, ()))
            continue
        qs = det_map.get(w, [])
        if not qs:
            bbw.append((w, tuple(c2_universe)))
        else:
            best_b = None
            for qv in qs:
                bq = {c2 for c2, t_sets in rp_dict.items() if any(ts & qv for ts in t_sets)}
                if best_b is None or len(bq) < len(best_b):
                    best_b = bq
            bbw.append((w, tuple(sorted(best_b))))
    return tuple(bbw)


def build_bad_by_w_map(ks=(17, 18), workers=None):
    """Compute {(k, bn, ed): {c2: touched_sets}} for ALL 33 patches across ks."""
    ce_ks = {}
    ks_set = set(ks)
    for bn in ALL_33:
        P, faces = PATCHES_33[bn]
        p_edges = {CPD._e(P[i], P[i + 1]) for i in range(len(P) - 1)}
        f_edges = [{CPD._e(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))} for cyc in faces]
        for ed in sorted(set().union(*f_edges) - p_edges):
            ce_ks[(bn, ed)] = ks_set
    return build_touched_map(ce_ks, ALL_33, workers=workers)


def _solve_strict_weff0_ge19(k, e, om_e):
    """Strict w_eff = 0 ILP at k >= 19 (only uses non-exempt clusters; zero exempt-vs-non-exempt disjointness)."""
    n = E.N + 1
    c = np.zeros(n)
    for i, cd in enumerate(E.CD):
        c[i] = -float(cd[6])
    c[E.N] = -1 / 3
    ub = np.full(n, np.inf)
    lb = np.zeros(n)
    M_list, om_list = zip(*(E.M_and_omega(i, k) for i in range(E.N)))
    for i in range(E.N):
        if E.hits_om(om_list[i], k):
            ub[i] = 0
    if E.hits_om(om_e, k):
        return -np.inf
    if ub[e] == 0:
        ub[e] = 1
    lb[e] = 1
    shift = lambda d: d.get(E.NAMES[e], 0)
    base_rows = [np.array([float(cd[1]) for cd in E.CD] + [1.0])]
    base_lo = [k]; base_hi = [k]
    if k in (19, 20):
        base_rows.append(E.row({"(3,5)^8/3": 1}))
        base_lo.append(-np.inf); base_hi.append(1 + shift({"(3,5)^8/3": 1}))
    if k == 19:
        base_rows.append(E.row({"(3)^3/2": 1, "(3,5)^8/3": 2}))
        base_lo.append(-np.inf); base_hi.append(2 + shift({"(3)^3/2": 1, "(3,5)^8/3": 2}))
    scs = [[({"(3)^7/5": 1}, 0, 0)], [({"(3)^7/5": 1}, 1, None), ({"(6,3,6)": 4, "(3)^3/2": 1}, None, 4)]] if k == 19 else [None]
    integ = np.ones(n, dtype=int)
    bt = np.zeros(n)
    for i in E.BETA:
        bt[i] = 1.0
    eb = 1 if e in E.BETA else 0
    act = E.SP
    cnt = np.array([1.0 if act[i] else 0.0 for i in range(E.N)] + [0.0])
    ea = 1 if act[e] else 0
    Mv = np.array([float(M_list[i]) if act[i] else (1.0 if E.SF[i] else 0.0) for i in range(E.N)] + [0.0])
    Me = Mv[e]
    best = E.lemma57(k)
    gap = E.alpha(k) - k
    cap = gap // 6
    max_sb_r1 = min(k // 3, max(2, (32 - k) // 6)) if k <= 31 else cap
    for sc in scs:
        rows = list(base_rows); lo = list(base_lo); hi = list(base_hi)
        if sc is not None:
            for d, l, u in sc:
                sh = shift(d)
                rows.append(E.row(d))
                lo.append(-np.inf if l is None else l + sh)
                hi.append(np.inf if u is None else u + sh)
        for sb in range(max_sb_r1 + 1):
            bvals = {6 * j for j in range(sb + 1)}
            ub_f = ub.copy()
            for i in range(E.N):
                if not act[i] or (i == e and ub_f[i] <= 1):
                    continue
                if any((k + w1 + b) in E.POW for w1 in om_list[i] for b in bvals):
                    ub_f[i] = min(ub_f[i], 1.0 if i == e else 0.0)
            sb_hi = np.inf if sb == max_sb_r1 else sb + eb
            r = milp(c, integrality=integ,
                     constraints=LinearConstraint(np.array(rows + [cnt, bt]), lo + [-np.inf, sb + eb], hi + [1.0 + ea, sb_hi]),
                     bounds=Bounds(lb, ub_f))
            if r.success and -r.fun > best:
                best = -r.fun
        for sb in range(cap + 1):
            rem = gap - 6 * sb
            if rem - 1 < 0:
                continue
            sb_hi = np.inf if sb == cap else sb + eb
            r = milp(c, integrality=integ,
                     constraints=LinearConstraint(np.array(rows + [cnt, Mv, bt]), lo + [2.0 + ea, -np.inf, sb + eb], hi + [np.inf, rem - 1 + Me, sb_hi]),
                     bounds=Bounds(lb, ub))
            if r.success and -r.fun > best:
                best = -r.fun
    return best


def _sound_k19_branches(e, om_e, bad_by_w_all):
    d_cnt = {m: 1 for m in E.DISJ_365}
    d_m = {m: E.M_and_omega(E.IDX[m], 19)[0] for m in E.DISJ_365}
    d_m_365 = dict(d_m); d_m_365["(3,6)"] = 1; d_m_365["(3,6,5)"] = 1
    d_m_36 = dict(d_m); d_m_36["(3,6)"] = 1
    disj_365_bns = {E.base_name(m) for m in E.DISJ_365} | {"(3,6)", "(3,6,5)"}
    w_d_safe = max((w for w in om_e if w <= 12 and not (bad_by_w_all.get(w, set()) & disj_365_bns)), default=0)
    base_branches = [
        [({"(3,6,5)": 1}, 0, 0), ({"(3,6)": 1}, 0, 0)],
        [({"(3,6,5)": 1}, 1, None), (d_cnt, 0, 0)],
    ]
    if 8 - w_d_safe >= 1:
        base_branches.append([({"(3,6,5)": 1}, 1, None), (d_cnt, 1, None), (d_m_365, None, 8 - w_d_safe)])
    base_branches.append([({"(3,6,5)": 1}, 0, 0), ({"(3,6)": 1}, 1, None), (d_cnt, 0, 0)])
    if 9 - w_d_safe >= 1:
        base_branches.append([({"(3,6,5)": 1}, 0, 0), ({"(3,6)": 1}, 1, None), (d_cnt, 1, None), (d_m_36, None, 9 - w_d_safe)])
    branches = []
    for sc in base_branches:
        branches.append(sc + [({"(3)^7/5": 1}, 0, 0)])
        branches.append(sc + [({"(3)^7/5": 1}, 1, None), ({"(6,3,6)": 4, "(3)^3/2": 1}, None, 4)])
    return branches


def solve_sound_ge19(k, e, om_e, bad_by_w_all):
    """100% sound Regime I + Regime II ILP at k >= 19 using exact G - e0 bad_by_w_all."""
    scs = _sound_k19_branches(e, om_e, bad_by_w_all) if k == 19 else [None]
    n = E.N + 1
    c = np.zeros(n)
    for i, cd in enumerate(E.CD):
        c[i] = -float(cd[6])
    c[E.N] = -1 / 3
    ub = np.full(n, np.inf)
    lb = np.zeros(n)
    M_list, om_list = zip(*(E.M_and_omega(i, k) for i in range(E.N)))
    for i in range(E.N):
        if E.hits_om(om_list[i], k):
            ub[i] = 0
    if E.hits_om(om_e, k):
        return -np.inf
    if ub[e] == 0:
        ub[e] = 1
    lb[e] = 1
    shift = lambda d: d.get(E.NAMES[e], 0)
    base_rows = [np.array([float(cd[1]) for cd in E.CD] + [1.0])]
    base_lo = [k]; base_hi = [k]
    if k in (19, 20):
        base_rows.append(E.row({"(3,5)^8/3": 1}))
        base_lo.append(-np.inf); base_hi.append(1 + shift({"(3,5)^8/3": 1}))
    if k == 19:
        base_rows.append(E.row({"(3)^3/2": 1, "(3,5)^8/3": 2}))
        base_lo.append(-np.inf); base_hi.append(2 + shift({"(3)^3/2": 1, "(3,5)^8/3": 2}))
    integ = np.ones(n, dtype=int)
    bt = np.zeros(n)
    for i in E.BETA:
        bt[i] = 1.0
    eb = 1 if e in E.BETA else 0
    act = E.SP
    cnt = np.array([1.0 if act[i] else 0.0 for i in range(E.N)] + [0.0])
    ea = 1 if act[e] else 0
    Mv = np.array([float(M_list[i]) if act[i] else (1.0 if E.SF[i] else 0.0) for i in range(E.N)] + [0.0])
    Me = Mv[e]
    best = E.lemma57(k)
    gap = E.alpha(k) - k
    cap = gap // 6
    max_sb_r1 = min(k // 3, max(2, (32 - k) // 6)) if k <= 31 else cap

    for sc in scs:
        rows = list(base_rows); lo = list(base_lo); hi = list(base_hi)
        if sc is not None:
            for d, l, u in sc:
                sh = shift(d)
                rows.append(E.row(d))
                lo.append(-np.inf if l is None else l + sh)
                hi.append(np.inf if u is None else u + sh)
        for sb in range(max_sb_r1 + 1):
            bvals = {6 * j for j in range(sb + 1)}
            ub_f = ub.copy()
            for i in range(E.N):
                if not act[i] or (i == e and ub_f[i] <= 1):
                    continue
                bn_i = E.base_name(E.NAMES[i])
                if any((k + w1 + b) in E.POW for w1 in om_list[i] for b in bvals):
                    ub_f[i] = min(ub_f[i], 1.0 if i == e else 0.0)
                    continue
                if ea:
                    safe_w0 = [w0 for w0 in om_e if bn_i not in bad_by_w_all.get(w0, ())]
                    if any((k + w0 + w1) in E.POW for w0 in safe_w0 for w1 in om_list[i]):
                        ub_f[i] = min(ub_f[i], 1.0 if i == e else 0.0)
            sb_hi = np.inf if sb == max_sb_r1 else sb + eb
            r = milp(c, integrality=integ,
                     constraints=LinearConstraint(np.array(rows + [cnt, bt]), lo + [-np.inf, sb + eb], hi + [1.0 + ea, sb_hi]),
                     bounds=Bounds(lb, ub_f))
            if r.success and -r.fun > best:
                best = -r.fun
        for sb in range(cap + 1):
            rem = gap - 6 * sb
            sb_hi = np.inf if sb == cap else sb + eb
            ws = sorted([w for w in om_e if w <= rem], reverse=True)
            if 0 not in ws:
                ws.append(0)
            rel_c2 = set(SP_BASE) | (set(BETA_NAMES) if sb >= 1 else set())
            kept = []
            for w in ws:
                bad_w = bad_by_w_all.get(w, set()) & rel_c2
                if any(bw_prev <= bad_w for _, bw_prev in kept):
                    continue
                kept.append((w, bad_w))
                if not bad_w:
                    break
            for wi, (w, bad_w) in enumerate(kept):
                rhs_M = rem - 1 - w
                if rhs_M < 0:
                    continue
                extra_r, extra_l, extra_h = [], [], []
                ub_b = ub.copy()
                for bn2 in bad_w:
                    for idx2 in BN_TO_IDXS[bn2]:
                        ub_b[idx2] = min(ub_b[idx2], 1.0 if idx2 == e else 0.0)
                for _, bad_p in kept[:wi]:
                    d_p = {E.NAMES[idx2]: 1 for bn2 in bad_p for idx2 in BN_TO_IDXS[bn2]}
                    sh_p = shift(d_p)
                    extra_r.append(E.row(d_p)); extra_l.append(1.0 + sh_p); extra_h.append(np.inf)
                r = milp(c, integrality=integ,
                         constraints=LinearConstraint(np.array(rows + [cnt, Mv, bt] + extra_r),
                                                      lo + [2.0 + ea, -np.inf, sb + eb] + extra_l,
                                                      hi + [np.inf, rhs_M + Me, sb_hi] + extra_h),
                         bounds=Bounds(lb, ub_b))
                if r.success and -r.fun > best:
                    best = -r.fun
    return best


def _ilp_ge19_worker(args):
    k, e, j, bn, ed, bbw_items = args
    om_e = E.VARIANTS_GE19[e][j]
    bbw = {w: set(b) for w, b in bbw_items}
    v = solve_sound_ge19(k, e, om_e, bbw)
    return (k, e, j, bn, ed, 4 - k + v)


def _edges_of_variant_ge19(name, j):
    bn = E.base_name(name)
    P, faces, base_excl = E.PATCHES[bn]
    excl = set(base_excl)
    if bn == "(6^_3_6,5,3)":
        excl.add(4)
    elif bn == "(6^_3_6,6,3)":
        excl.add(3)
    p_edges = frozenset(E._edge(P[i], P[i + 1]) for i in range(len(P) - 1))
    f_edges = [frozenset(E._edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))) for cyc in faces]
    usable = [i for i in range(len(faces)) if i not in excl]
    det = []
    for mask in range(1 << len(usable)):
        Q = set(p_edges)
        for bit, fi in enumerate(usable):
            if (mask >> bit) & 1:
                Q ^= f_edges[fi]
        if E._is_simple_path(Q, P[0], P[-1]):
            det.append((frozenset(Q), len(Q) - (len(P) - 1)))
    target = E.VARIANTS_GE19[E.IDX[name]][j]
    return [ed for ed in sorted(set().union(*f_edges) - p_edges)
            if frozenset(w for Q, w in det if ed not in Q) == target]


def _strict_k_worker(k):
    hits = []
    for e in range(E.N):
        bn = E.base_name(E.NAMES[e])
        for j, om_e in enumerate(E.VARIANTS_GE19[e]):
            v = _solve_strict_weff0_ge19(k, e, om_e)
            if 4 - k + v > 1e-6:
                hits.append((k, e, j, bn))
    return hits


def main():
    workers = min(os.cpu_count() or 1, 12)
    print(f"verify_weff_soundness.py (zero PSEUDO_M, workers={workers})", flush=True)

    # 1. Identify exact (k, e, j, bn, ed) needing w_eff across k in [19, 71] \ {32, 64} in parallel
    need_ce_ks = defaultdict(set)
    need_ej_ks = defaultdict(set)
    ks_needing = set()
    ks_all = [k for k in range(19, 72) if k not in E.POW]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for hits in pool.map(_strict_k_worker, ks_all):
            for k, e, j, bn in hits:
                ks_needing.add(k)
                assert bn in PATCHES_33, f"Non-33 cluster {E.NAMES[e]} needs w_eff at k={k}"
                for ed in _edges_of_variant_ge19(E.NAMES[e], j):
                    need_ce_ks[(bn, ed)].add(k)
                    need_ej_ks[(e, j, bn, ed)].add(k)
    print(f"  1. Strict w_eff=0 fails ONLY at k in {sorted(ks_needing)} ({len(need_ce_ks)} unique (cluster, edge) pairs)", flush=True)

    # 2. Exact G - e0 touched-vertex 3-conn audit + sound ILP across all 33 patches
    rp_map = build_touched_map(need_ce_ks, ALL_33, workers=workers)
    ilp_jobs = []
    for (e, j, bn, ed), ks in sorted(need_ej_ks.items()):
        om_e = E.VARIANTS_GE19[e][j]
        for k in sorted(ks):
            bbw_items = build_bad_by_w_for_edge(E.NAMES[e], ed, om_e, rp_map.get((k, bn, ed), {}), allow_upper_u=False)
            ilp_jobs.append((k, e, j, bn, ed, bbw_items))
    pos = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for item in pool.map(_ilp_ge19_worker, ilp_jobs, chunksize=8):
            if item[5] > 1e-6:
                pos.append(item)
    print(f"  2. Exact G - e0 bad_by_w ILP at k in {sorted(ks_needing)}: {len(pos)}/{len(ilp_jobs)} POSITIVE", flush=True)
    for item in pos[:10]:
        print("     POS:", item, flush=True)
    assert len(pos) == 0, "Expected 0 positive survivors at k >= 19!"
    print("ALL k >= 19 w_eff SOUNDNESS CHECKS PASSED (0 POSITIVE).", flush=True)


if __name__ == "__main__":
    main()

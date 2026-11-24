#!/usr/bin/env python3
"""
test_single_shift.py - Test k in {17, 18} (std & exempt) with ZERO PSEUDO_M,
combining:
  1. HK 9-face counting bound (Cor. 2.3(5) + Lemma 2.2(3)):
     - k = 18: m_9 <= 1  =>  |(3)^3/2| + 2|(3,5)^8/3| <= 2 (+ shift)
     - k = 17: m_9 <= 1  OR  (m_9 == 2  =>  |(3)^3/2| + 2|(3,5)^8/3| <= 4 and all other S_F = 0)
  2. Exact 0-survivor D_k(T) sets from check_pseudo_disjoint.py + Single-Pseudocluster Shift
     (Lemma 3.4(2) + Lemma 4.2 on C_rem, never feeding gapped sets into Lemma 4.2).
"""
import os
import sys
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

import ilps_e2c as E
import check_pseudo_disjoint as CPD
import verify_weff_soundness as VWS

E.USE_PSEUDO = False
E.VARIANTS_LE18 = [E.compute_degraded_variants(n, allow_upper_u=True) for n in E.NAMES]
E.VARIANTS_GE19 = [E.compute_degraded_variants(n, allow_upper_u=False) for n in E.NAMES]

# Shift types: name -> (patch_key_in_CPD, exact_Omega, is_in_Pi_f)
# When is_in_Pi_f is True (as for "(5)"), Lemma 3.4(1) already forbids r2 == 0 (sharing a vertex on \partial f),
# so disjointness from c2 in S_F requires only r2_pos == [] in check_pseudo_disjoint.
PSEUDO_TYPES = {
    "(3)^3/2": ("(3,9)", frozenset({0, 1, 6, 7}), False),
    "(3)^7/5": ("(3,10)", frozenset({0, 1, 7, 8}), False),
    "(3,5)^8/3": ("(9,3,5)", frozenset({0, 1, 2, 3, 5, 6, 7}), False),
    "(5)": ("(5)", frozenset({0, 3}), True),
}


def expand_sf_names(base_set):
    out = set()
    for n in E.NAMES:
        if not E.SF[E.IDX[n]]:
            continue
        if n == "(5,9,3,5^3)":
            if "(9,3,5^3)" in base_set:
                out.add(n)
        elif E.base_name(n) in base_set:
            out.add(n)
    return out


def build_D_sets(ks=(17, 18)):
    D = {}
    for k in ks:
        D[k] = {}
        for tname, (pname, _, in_pi_f) in PSEUDO_TYPES.items():
            ok_base = set()
            for c2 in CPD.SF_PATCHES:
                s = CPD.check_pair(pname, c2, [k])[k]
                if in_pi_f:
                    if not s["r2_pos"]:
                        ok_base.add(c2)
                else:
                    if not s["r2_0"] and not s["r2_pos"]:
                        ok_base.add(c2)
            ok_set = expand_sf_names(ok_base)
            # (3)^7/5 and (3)^4/3 are 3-faces adjacent only to >=10-faces, so by cubicity
            # they cannot share a vertex with any 9-face, 3-face (Cor. 2.3(1)), or 5-face
            # (maximality) of (3,9) or (9,3,5). Symmetrically, (3)^3/2 is a (f, 9, >=11) 3-face,
            # so by cubicity it is vertex-disjoint from (3,10) (and r2_pos == [] by CPD).
            if tname in ("(3)^3/2", "(3,5)^8/3"):
                ok_set.update(("(3)^7/5", "(3)^4/3"))
            if tname == "(3)^7/5" and not CPD.check_pair("(3,10)", "(3)", [k])[k]["r2_pos"]:
                ok_set.add("(3)^3/2")
            # Pi_f-maximality forbids r2==0 merges into larger clusters in S_all:
            #   - (3,9) + (3,5^3) -> (3,9,3,5^3) / (3,9,5^3,3) in S_all (and r2_pos == [] by CPD; HK Lemma 3.14(1))
            #   - (9,3,5) + (3) / (3,5) / (3,5^3) -> (3,9,3,5) / (5,3,9,3,5) / (5,3,9,3,5^3) in S_all (and r2_pos == [] by CPD)
            if tname == "(3)^3/2" and not CPD.check_pair("(3,9)", "(3,5^3)", [k])[k]["r2_pos"]:
                ok_set.add("(3,5^3)")
            if tname == "(3,5)^8/3":
                for c2, targets in (("(3)", ("(3)^3/2",)), ("(3,5)", ("(3,5)^7/3", "(3,5)^8/3")), ("(3,5^3)", ("(3,5^3)",))):
                    if not CPD.check_pair("(9,3,5)", c2, [k])[k]["r2_pos"]:
                        ok_set.update(targets)
            D[k][tname] = ok_set
    return D


def build_R0_sets(D, ks=(17, 18)):
    r"""For each k and pseudocluster shift t in {(3)^3/2, (3)^7/5, (3,5)^8/3}, return the set of
    S_F cluster names NOT in D[k][t] that have r2_pos == [] in check_pseudo_disjoint (so they can
    only intersect t at the unique free endpoint vertex v of E(g) cap E(f) on \partial f)."""
    R0 = {}
    for k in ks:
        R0[k] = {}
        for tname in ("(3)^3/2", "(3)^7/5", "(3,5)^8/3"):
            pname = PSEUDO_TYPES[tname][0]
            r0_base = set()
            for c2 in CPD.SF_PATCHES:
                s = CPD.check_pair(pname, c2, [k])[k]
                if not s["r2_pos"]:
                    r0_base.add(c2)
            R0[k][tname] = expand_sf_names(r0_base) - D[k][tname]
        R0[k]["(5)"] = set()
    return R0


def _build_k_context(k, D_k, R0_k=None):
    if R0_k is None:
        R0_k = build_R0_sets({k: D_k}, (k,))[k]
    n = E.N + 1
    c = np.zeros(n)
    for i, cd in enumerate(E.CD):
        c[i] = -float(cd[6])
    c[E.N] = -1 / 3
    integ = np.ones(n, dtype=int)
    M_list, om_list = zip(*(E.M_and_omega(i, k) for i in range(E.N)))
    gap = 32 - k
    cap = gap // 6
    bt = np.zeros(n)
    for i in E.BETA:
        bt[i] = 1.0
    cnt_F = np.array([1.0 if E.SF[i] else 0.0 for i in range(E.N)] + [0.0])
    Mv_F = np.array([float(M_list[i]) if E.SF[i] else 0.0 for i in range(E.N)] + [0.0])
    p_row = np.array([float(cd[1]) for cd in E.CD] + [1.0])

    D_cnt = {t: np.array([1.0 if E.NAMES[i] in D_k[t] else 0.0 for i in range(E.N)] + [0.0]) for t in PSEUDO_TYPES}
    D_M = {t: np.array([float(M_list[i]) if E.NAMES[i] in D_k[t] else 0.0 for i in range(E.N)] + [0.0]) for t in PSEUDO_TYPES}
    # Combined D_k[t] U R0_k[t] vectors (used in Cubicity-v Branch (1a) when e occupies v of g)
    DR_set = {t: (D_k[t] | R0_k[t]) for t in PSEUDO_TYPES}
    DR_cnt = {t: np.array([1.0 if E.NAMES[i] in DR_set[t] else 0.0 for i in range(E.N)] + [0.0]) for t in PSEUDO_TYPES}
    DR_M = {t: np.array([float(M_list[i]) if E.NAMES[i] in DR_set[t] else 0.0 for i in range(E.N)] + [0.0]) for t in PSEUDO_TYPES}
    # Sub-cluster (3) inside (3,5)^7/3: by Lemma 5.4(3b), the 3-face t of (3,5)^7/3 is incident
    # only to (f, 5-face, >=10-face), so by cubicity V(t) is vertex-disjoint from (3,9) even if
    # the 5-face touches the 9-face off \partial f. Thus each (3,5)^7/3 contributes a disjoint
    # {0, 1} sub-cluster (M_sub = 1) to C_rem for (3)^3/2.
    idx_35_73 = E.IDX["(3,5)^7/3"]
    if "(3,5)^7/3" not in D_k["(3)^3/2"]:
        D_cnt["(3)^3/2"][idx_35_73] = 1.0
        D_M["(3)^3/2"][idx_35_73] = 1.0
    if "(3,5)^7/3" not in DR_set["(3)^3/2"]:
        DR_cnt["(3)^3/2"][idx_35_73] = 1.0
        DR_M["(3)^3/2"][idx_35_73] = 1.0
    # Symmetrically, the 3-face t of (3,5)^8/3 is incident only to (f, 5-face, 9-face), so by cubicity
    # V(t) is vertex-disjoint from (3,10) (every vertex of (3,10) touches a 10-face or a distinct 3-face).
    # Thus each (3,5)^8/3 contributes a disjoint {0, 1} sub-cluster (M_sub = 1) to C_rem for (3)^7/5.
    idx_35_83 = E.IDX["(3,5)^8/3"]
    if "(3,5)^8/3" not in D_k["(3)^7/5"]:
        D_cnt["(3)^7/5"][idx_35_83] = 1.0
        D_M["(3)^7/5"][idx_35_83] = 1.0
    if "(3,5)^8/3" not in DR_set["(3)^7/5"]:
        DR_cnt["(3)^7/5"][idx_35_83] = 1.0
        DR_M["(3)^7/5"][idx_35_83] = 1.0

    # Every cluster contributing distinct 9-faces on \partial f (weight = 2 * #9-faces on \partial f,
    # except (3)^3/2 which has weight 1 since at most two (3)^3/2 can share one 9-face).
    # By Cor. 2.3(5) + Lemma 3.4(1) + Lemma 5.8(1,2), all these 9-faces on \partial f are mutually distinct
    # and disjoint. (6^_9_6) is excluded because its 9-face is an upper cap, not on \partial f.
    d9_dict = {"(3)^3/2": 1, "(3,5)^8/3": 2}
    for nm in E.NAMES:
        if nm != "(6^_9_6)" and "9" in nm:
            n9_on_f = nm.count("9")
            d9_dict[nm] = 2 * n9_on_f
    # For k=17 with m_9 == 2 (two disjoint 9-faces g1, g2 on \partial f -> 17+7+7=31):
    # any S_F cluster c outside d9_dict containing a 3-face t on \partial f that cannot be
    # adjacent to a 9-face on \partial f is (by cubicity at V(t)) vertex-disjoint from both
    # g1 and g2, forcing a 32-cycle f ^ g1 ^ g2 ^ t (17+7+7+1=32).
    _m9_2_forb = {"(3)^7/5", "(3)^4/3", "(3,5)^7/3", "(3,5^3)", "(3,6)", "(3,5,3)"}
    other_sf = {
        E.NAMES[i]: 1
        for i in range(E.N)
        if E.SF[i]
        and E.NAMES[i] not in d9_dict
        and 1 in om_list[i]
        and (E.NAMES[i] in D_k["(3)^3/2"] or E.NAMES[i] in _m9_2_forb)
    }
    return (n, c, integ, M_list, om_list, gap, cap, bt, cnt_F, Mv_F, p_row, D_k, D_cnt, D_M, DR_set, DR_cnt, DR_M, d9_dict, other_sf)


def _variant_edges(name, allow_upper_u=True):
    """Return list of (om_frozenset, raw_edge_list, has_outer) aligned with E.VARIANTS_LE18[IDX[name]]."""
    bn = E.base_name(name)
    P, faces, base_excl = E.PATCHES[bn]
    excl = set(base_excl)
    if not allow_upper_u:
        if bn == "(6^_3_6,5,3)":
            excl.add(4)
        elif bn == "(6^_3_6,6,3)":
            excl.add(3)
    f_edges = [frozenset(E._edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))) for cyc in faces]
    p_edges = frozenset(E._edge(P[i], P[i + 1]) for i in range(len(P) - 1))
    all_nb = set().union(*f_edges) - p_edges
    usable = [i for i in range(len(faces)) if i not in excl]
    det = []
    for mask in range(1 << len(usable)):
        Q = set(p_edges)
        for bit, fi in enumerate(usable):
            if (mask >> bit) & 1:
                Q ^= f_edges[fi]
        if E._is_simple_path(Q, P[0], P[-1]):
            det.append((frozenset(Q), len(Q) - (len(P) - 1)))
    by_om = {}
    for ed in sorted(all_nb):
        om = frozenset(w for Q, w in det if ed not in Q)
        inc_cnt = sum(1 for fe in f_edges if ed in fe)
        rec = by_om.setdefault(om, {"eds": [], "has_outer": False})
        rec["eds"].append(ed)
        if inc_cnt == 1:
            rec["has_outer"] = True
    variants = sorted(by_om.keys(), key=lambda om: (max(om), sorted(om)))
    return [(om, by_om[om]["eds"], by_om[om]["has_outer"]) for om in variants]


def build_variant_e0_meta(k, D_k):
    """Exhaustively compute per-variant G - e0 metadata for k in {17, 18}:
    Returns dict[(e, j)] = (g9_modes_tuple, disj_t_frozenset):
      - g9_modes_tuple: exact feasible external-9-face modes among ('332', '331', '358') or (None,)
        verified in G - e0 via CPD.check_pair_minus_e0.
      - disj_t_frozenset: shift types t in PSEUDO_TYPES provably disjoint from exempt cluster e in G - e0
        (0 r2_0 and 0 r2_pos survivors for every edge producing variant (e, j), plus pure cubicity for (3)^*).
    """
    meta = {}
    for e in range(E.N):
        nm = E.NAMES[e]
        bn = E.base_name(nm)
        vinfo = _variant_edges(nm, allow_upper_u=(k <= 18))
        for j, (om_e, eds, has_outer) in enumerate(vinfo):
            # 1. Exact feasible g9_modes when g9_exempt=True
            if not has_outer:
                g9_modes = (None,)
            elif bn not in CPD.SF_PATCHES:
                g9_modes = ("332", "358")
            else:
                modes = []
                # "332": (3, 9_bad, 3), r2 >= 1 only
                if any(sum(CPD.check_pair_minus_e0("(3,9,3)", bn, k, avoid_edge_in_c2=ed, require_glued_edge_in_c2=ed)) > 0 for ed in eds):
                    modes.append("332")
                else:
                    # "331": (3, 9_bad); for (3,5^3) r2==0 contradicts Pi_f-maximality ((9,3,5^3)/(9,5^3,3) in S_all)
                    ar0_331 = (bn != "(3,5^3)")
                    if any(sum(CPD.check_pair_minus_e0("(3,9)", bn, k, avoid_edge_in_c2=ed, require_glued_edge_in_c2=ed, allow_r2_0=ar0_331)) > 0 for ed in eds):
                        modes.append("331")
                # "358": (9_bad, 3, 5); for (3,5^3) and (3,5), r2==0 surviving end contradicts Pi_f-maximality
                ar0_358 = (bn not in ("(3,5^3)", "(3,5)"))
                if any(sum(CPD.check_pair_minus_e0("(9,3,5)", bn, k, avoid_edge_in_c2=ed, require_glued_edge_in_c2=ed, allow_r2_0=ar0_358)) > 0 for ed in eds):
                    modes.append("358")
                g9_modes = tuple(modes) if modes else (None,)

            # 2. Exact G - e0 disjointness of shift t vs exempt (e, j)
            disj_t = set()
            if E.SF[e] and bn in CPD.SF_PATCHES:
                for tname, (pname, _, _) in PSEUDO_TYPES.items():
                    if nm not in D_k[tname]:
                        continue
                    # Pure cubicity disjointness (independent of cycles / e0):
                    if tname in ("(3)^3/2", "(3,5)^8/3") and nm in ("(3)^7/5", "(3)^4/3"):
                        disj_t.add(tname)
                        continue
                    if tname == "(3)^7/5" and nm == "(3)^3/2":
                        disj_t.add(tname)
                        continue
                    # Exhaustive G - e0 gluing check: require 0 r2_0 AND 0 r2_pos for EVERY edge producing (e, j)
                    if all(CPD.check_pair_minus_e0(pname, bn, k, avoid_edge_in_c2=ed) == (0, 0) for ed in eds):
                        disj_t.add(tname)
            meta[(e, j)] = (g9_modes, frozenset(disj_t))
    return meta


def _run_one_ctx(k, ctx, e, om_e, g9_exempt=False, g9_modes_override=None, disj_t=None, r0_t=None, r0_ends=None, bad_by_w=None):
    n, c, integ, M_list, om_list, gap, cap, bt, cnt_F, Mv_F, p_row, D_k, D_cnt, D_M, DR_set, DR_cnt, DR_M, d9_dict, other_sf = ctx
    ub_base = np.full(n, np.inf)
    lb_base = np.zeros(n)
    for i in range(E.N):
        if E.hits_om(om_list[i], k):
            ub_base[i] = 0
    if e is not None:
        if E.hits_om(om_e, k):
            return -np.inf, None
        if ub_base[e] == 0:
            ub_base[e] = 1
        lb_base[e] = 1

    ea = 1 if (e is not None and E.SF[e]) else 0
    eb = 1 if (e is not None and e in E.BETA) else 0
    Me = Mv_F[e] if e is not None else 0.0
    best, bsol = (E.lemma57(k), {"lemma57": True}) if e is None else (-np.inf, None)
    use_bbw = (bad_by_w is not None and any(bad_by_w.values()))
    sf_bns = {E.base_name(E.NAMES[i]) for i in range(E.N) if E.SF[i]} if use_bbw else None
    shift_e = (lambda d: d.get(E.NAMES[e], 0)) if e is not None else (lambda d: 0)

    # At k=17 with m_9 == 2 (two clean 9-faces g1, g2 on \partial f -> 17+7+7=31):
    # if e in other_sf STILL has 1 in om_e, then e has a clean 3-face t on \partial f avoiding e0
    # whose other neighbors are never 9-faces (Lemma 5.4/5.4a(3)), so f ^ g1 ^ g2 ^ t is a 32-cycle
    # avoiding e0 -> m_9 == 2 is infeasible (sh_other = 0, contradicting lb_base[e] = 1).
    sh_other = 1 if (e is not None and E.NAMES[e] in other_sf and 1 not in om_e) else 0

    ptypes = list(PSEUDO_TYPES.keys())
    if g9_modes_override is not None:
        g9_modes = g9_modes_override if g9_exempt else (None,)
    else:
        g9_modes = ("332", "358") if g9_exempt else (None,)

    d9_row = E.row(d9_dict)
    for g9_mode in g9_modes:
        if e is None:
            sh9 = 0
        elif E.NAMES[e] in d9_dict or g9_mode in ("332", "358"):
            sh9 = 2
        elif g9_mode == "331":
            sh9 = 1
        else:
            sh9 = 0
        m9_branches = [(2.0 + sh9, [(d9_row, -np.inf, 2.0 + sh9)])]
        if k == 17:
            # In m_9^clean == 2 (two distinct clean 9-faces g1, g2 on \partial f -> 17+7+7=31):
            # if e is a d9_dict cluster (other than (3)^3/2 or (3,5)^8/3) with 1 in om_e, then e has
            # a clean 3-face t on \partial f avoiding e0. If e's own 9-face g_e is degraded (distinct
            # from g1, g2), V(t) is disjoint from g1 and g2 by cubicity -> 32-cycle f^g1^g2^t avoiding e0!
            # Otherwise g_e is one of {g1, g2} (clean), so total d9_dict <= 4 (sh9_m92 = 0).
            if e is not None and E.NAMES[e] in d9_dict and E.NAMES[e] not in ("(3)^3/2", "(3,5)^8/3") and 1 in om_e and g9_mode is None:
                sh9_m92 = 0
            else:
                sh9_m92 = sh9
            m9_branches.append((4.0 + sh9_m92, [
                (d9_row, -np.inf, 4.0 + sh9_m92),
                (E.row(other_sf), -np.inf, float(sh_other)),
            ]))
        for m9_hi, m9_extra in m9_branches:
            for mask in range(1 << len(ptypes)):
                present = [ptypes[b] for b in range(len(ptypes)) if (mask >> b) & 1]
                rows = [p_row] + [r for r, _, _ in m9_extra]
                lo = [float(k)] + [l for _, l, _ in m9_extra]
                hi = [float(k)] + [h for _, _, h in m9_extra]
                for b, t in enumerate(ptypes):
                    sh = 1 if (e is not None and E.NAMES[e] == t) else 0
                    if g9_mode == "332" and t == "(3)^3/2":
                        sh = max(sh, 2)
                    elif g9_mode == "331" and t == "(3)^3/2":
                        sh = max(sh, 1)
                    elif g9_mode == "358" and t == "(3,5)^8/3":
                        sh = max(sh, 1)
                    rows.append(E.row({t: 1}))
                    if (mask >> b) & 1:
                        lo.append(1.0 + sh)
                        hi.append(np.inf)
                    else:
                        lo.append(0.0)
                        hi.append(float(sh))

                def rec_shift(idx, cur_r, cur_l, cur_h, cur_ub, used_e_ends=0):
                    nonlocal best, bsol
                    if idx == len(present):
                        if e is not None:
                            for sb in range(cap + 1):
                                bvals = {6 * j for j in range(sb + 1)}
                                if eb and 6 in om_e:
                                    bvals |= {b + 6 for b in bvals}
                                if ea:
                                    if use_bbw:
                                        if any(
                                            any((k + w0 + b) in E.POW for b in bvals)
                                            and not (bad_by_w.get(w0, set()) & VWS.BETA_NAMES)
                                            for w0 in om_e
                                        ):
                                            continue
                                    elif any((k + w0 + b) in E.POW for w0 in om_e for b in bvals):
                                        continue
                                ub1 = cur_ub.copy()
                                for i in range(E.N):
                                    if not E.SF[i]:
                                        continue
                                    if use_bbw:
                                        bn_i = E.base_name(E.NAMES[i])
                                        if any((k + w1 + b) in E.POW for w1 in om_list[i] for b in bvals):
                                            ub1[i] = min(ub1[i], 1.0 if i == e else 0.0)
                                        elif ea:
                                            kill = False
                                            for w0 in om_e:
                                                bw0 = bad_by_w.get(w0, set())
                                                if bn_i in bw0:
                                                    continue
                                                for w1 in om_list[i]:
                                                    for b in bvals:
                                                        if (k + w0 + w1 + b) in E.POW and (b == 0 or not (bw0 & VWS.BETA_NAMES)):
                                                            kill = True
                                                            break
                                                    if kill:
                                                        break
                                                if kill:
                                                    break
                                            if kill:
                                                ub1[i] = min(ub1[i], 1.0 if i == e else 0.0)
                                    else:
                                        om0 = om_e if ea else frozenset({0})
                                        if any((k + w0 + w1 + b) in E.POW for w0 in om0 for w1 in om_list[i] for b in bvals):
                                            ub1[i] = min(ub1[i], 1.0 if i == e else 0.0)
                                sb_hi = np.inf if sb == cap else sb + eb
                                r = milp(
                                    c,
                                    integrality=integ,
                                    constraints=LinearConstraint(np.array(cur_r + [cnt_F, bt]), cur_l + [-np.inf, sb + eb], cur_h + [1.0 + ea, sb_hi]),
                                    bounds=Bounds(lb_base, ub1),
                                )
                                if r.success and -r.fun > best:
                                    best, bsol = -r.fun, E.fmt_sol(r.x)
                        for sb in range(cap + 1):
                            rem = gap - 6 * sb
                            sb_hi = np.inf if sb == cap else sb + eb
                            if not use_bbw:
                                w_eff = (
                                    (max((w for w in om_e if w <= rem), default=0) if ea else (6 if (eb and 6 in om_e and 6 <= rem) else 0))
                                    if e is not None
                                    else 0
                                )
                                rhs_M = rem - 1 - w_eff
                                if rhs_M < 0:
                                    continue
                                r = milp(
                                    c,
                                    integrality=integ,
                                    constraints=LinearConstraint(
                                        np.array(cur_r + [cnt_F, Mv_F, bt]),
                                        cur_l + [2.0 + ea, -np.inf, sb + eb],
                                        cur_h + [np.inf, rhs_M + Me * ea, sb_hi],
                                    ),
                                    bounds=Bounds(lb_base, cur_ub),
                                )
                                if r.success and -r.fun > best:
                                    best, bsol = -r.fun, E.fmt_sol(r.x)
                            else:
                                if ea:
                                    ws = sorted([w for w in om_e if w <= rem], reverse=True)
                                    if 0 not in ws:
                                        ws.append(0)
                                elif eb and 6 in om_e and 6 <= rem:
                                    ws = [6, 0]
                                else:
                                    ws = [0]
                                rel_c2 = sf_bns | (set(VWS.BETA_NAMES) if sb >= 1 else set())
                                kept = []
                                for w in ws:
                                    bad_w = bad_by_w.get(w, set()) & rel_c2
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
                                    ub_b = cur_ub.copy()
                                    for bn2 in bad_w:
                                        for idx2 in VWS.BN_TO_IDXS[bn2]:
                                            ub_b[idx2] = min(ub_b[idx2], 1.0 if idx2 == e else 0.0)
                                    for _, bad_p in kept[:wi]:
                                        d_p = {E.NAMES[idx2]: 1 for bn2 in bad_p for idx2 in VWS.BN_TO_IDXS[bn2]}
                                        sh_p = shift_e(d_p)
                                        extra_r.append(E.row(d_p))
                                        extra_l.append(1.0 + sh_p)
                                        extra_h.append(np.inf)
                                    r = milp(
                                        c,
                                        integrality=integ,
                                        constraints=LinearConstraint(
                                            np.array(cur_r + [cnt_F, Mv_F, bt] + extra_r),
                                            cur_l + [2.0 + ea, -np.inf, sb + eb] + extra_l,
                                            cur_h + [np.inf, rhs_M + Me * ea, sb_hi] + extra_h,
                                        ),
                                        bounds=Bounds(lb_base, ub_b),
                                    )
                                    if r.success and -r.fun > best:
                                        best, bsol = -r.fun, E.fmt_sol(r.x)
                        return

                    t = present[idx]
                    _, om_t, _ = PSEUDO_TYPES[t]
                    w1 = max(om_t)

                    def run_with_pool(pool_set, pool_cnt, pool_M, use_e_om, next_used_ends=used_e_ends, extra_r=(), extra_l=(), extra_h=()):
                        e_in_P = e is not None and pool_cnt[e] > 0
                        t_in_P = pool_cnt[E.IDX[t]] > 0
                        sh_cnt = (1 if e_in_P else 0) + (1 if t_in_P else 0)
                        sh_M = (pool_M[e] if e_in_P else 0.0) + (pool_M[E.IDX[t]] if t_in_P else 0.0)

                        om_e_eff = om_e if use_e_om else frozenset({0})
                        if use_e_om and any((k + wa + wc) in E.POW for wa in om_t for wc in om_e_eff):
                            return

                        br_r = cur_r + list(extra_r)
                        br_l = cur_l + list(extra_l)
                        br_h = cur_h + list(extra_h)

                        # Branch A: |C_rem| == 0
                        rec_shift(idx + 1, br_r + [pool_cnt], br_l + [float(sh_cnt)], br_h + [float(sh_cnt)], cur_ub, next_used_ends)

                        # Branch B: |C_rem| == 1
                        ub_b = cur_ub.copy()
                        for i in range(E.N):
                            if pool_cnt[i] == 0:
                                continue
                            om_i = om_list[i] if E.NAMES[i] in pool_set else frozenset({0, 1})
                            if use_bbw and use_e_om:
                                bn_i = E.base_name(E.NAMES[i])
                                safe_wc = [wc for wc in om_e_eff if wc == 0 or (bn_i not in bad_by_w.get(wc, set()))]
                            else:
                                safe_wc = om_e_eff
                            if any((k + wa + wb + wc) in E.POW for wa in om_t for wb in om_i for wc in safe_wc):
                                keep = (1 if (e is not None and i == e) else 0) + (1 if E.NAMES[i] == t else 0)
                                ub_b[i] = min(ub_b[i], float(keep))
                        rec_shift(idx + 1, br_r + [pool_cnt], br_l + [1.0 + sh_cnt], br_h + [1.0 + sh_cnt], ub_b, next_used_ends)

                        # Branch C: |C_rem| >= 2
                        if not (use_bbw and use_e_om):
                            w0 = max((w for w in om_e_eff if w1 + w <= gap), default=0)
                            rhs_rem = gap - 1 - w1 - w0
                            if rhs_rem >= 2:
                                rec_shift(
                                    idx + 1,
                                    br_r + [pool_cnt, pool_M],
                                    br_l + [2.0 + sh_cnt, -np.inf],
                                    br_h + [np.inf, float(rhs_rem + sh_M)],
                                    cur_ub,
                                    next_used_ends,
                                )
                        else:
                            pool_full_bns = {E.base_name(nm) for nm in pool_set}
                            ws0 = sorted([w for w in om_e if w1 + w <= gap], reverse=True)
                            if 0 not in ws0:
                                ws0.append(0)
                            kept0 = []
                            for w0 in ws0:
                                bad_w = bad_by_w.get(w0, set()) & pool_full_bns
                                if any(bw_prev <= bad_w for _, bw_prev in kept0):
                                    continue
                                kept0.append((w0, bad_w))
                                if not bad_w:
                                    break
                            for wi, (w0, bad_w) in enumerate(kept0):
                                rhs_rem = gap - 1 - w1 - w0
                                if rhs_rem < 2:
                                    continue
                                er2, el2, eh2 = [], [], []
                                ub_c = cur_ub.copy()
                                for bn2 in bad_w:
                                    for idx2 in VWS.BN_TO_IDXS[bn2]:
                                        if E.NAMES[idx2] in pool_set:
                                            keep = (1 if idx2 == e else 0) + (1 if E.NAMES[idx2] == t else 0)
                                            ub_c[idx2] = min(ub_c[idx2], float(keep))
                                for _, bad_p in kept0[:wi]:
                                    d_p = {E.NAMES[idx2]: 1 for bn2 in bad_p for idx2 in VWS.BN_TO_IDXS[bn2] if E.NAMES[idx2] in pool_set}
                                    sh_p = shift_e(d_p) + (1 if t in d_p else 0)
                                    er2.append(E.row(d_p))
                                    el2.append(1.0 + sh_p)
                                    eh2.append(np.inf)
                                rec_shift(
                                    idx + 1,
                                    br_r + [pool_cnt, pool_M] + er2,
                                    br_l + [2.0 + sh_cnt, -np.inf] + el2,
                                    br_h + [np.inf, float(rhs_rem + sh_M)] + eh2,
                                    ub_c,
                                    next_used_ends,
                                )

                    if e is not None and disj_t is not None and t in disj_t:
                        run_with_pool(D_k[t], D_cnt[t], D_M[t], use_e_om=True)
                    elif e is not None and r0_t is not None and t in r0_t:
                        # Cubicity-v split for pseudocluster t=(base, g): e has r2_pos==0 in G-e0,
                        # so e can only intersect t at a free endpoint vertex v of E(g) cap E(f),
                        # which must be one of e's two endpoints (left=1, right=2) in avail_ends.
                        # Since distinct shift types have distinct g-faces (9 vs 10, or else (3,9,3,5) in S_all),
                        # by cubicity at e's endpoints each endpoint can be claimed by AT MOST ONE shift type!
                        # Branch (1b): e avoids v => e is provably disjoint from t in G-e0 (use_e_om=True).
                        run_with_pool(D_k[t], D_cnt[t], D_M[t], use_e_om=True)
                        # Branch (1a): e occupies v at one unclaimed endpoint bit in avail_ends:
                        avail = (r0_ends[t] if (r0_ends is not None and t in r0_ends) else 3) & (~used_e_ends)
                        for bit in (1, 2):
                            if not (avail & bit):
                                continue
                            if t == "(3)^3/2" and E.NAMES[e] != "(3)^3/2":
                                run_with_pool(DR_set[t], DR_cnt[t], DR_M[t], use_e_om=False,
                                              next_used_ends=(used_e_ends | bit),
                                              extra_r=(d9_row,), extra_l=(-np.inf,), extra_h=(m9_hi - 1.0,))
                            else:
                                run_with_pool(DR_set[t], DR_cnt[t], DR_M[t], use_e_om=False,
                                              next_used_ends=(used_e_ends | bit))
                    else:
                        run_with_pool(D_k[t], D_cnt[t], D_M[t], use_e_om=False)

                rec_shift(0, rows, lo, hi, ub_base, 0)
    return best, bsol


_W_K = None
_W_CTX = None


def _init_worker(k, D_k):
    global _W_K, _W_CTX
    _W_K = k
    _W_CTX = _build_k_context(k, D_k)


def _worker_task(ejgm):
    e, j, g9, g9_modes, disj_t = ejgm
    om_e = E.VARIANTS_LE18[e][j]
    v, sol = _run_one_ctx(_W_K, _W_CTX, e, om_e, g9, g9_modes_override=g9_modes, disj_t=disj_t)
    return e, j, v, sol


def _edge_e0_meta_for_cluster(args):
    """Worker helper: compute exact per-edge (om_e, g9_modes, disj_t, inc_chain, ear_only) for cluster e."""
    k, D_k, e = args
    nm = E.NAMES[e]
    bn = E.base_name(nm)
    P, faces, base_excl = E.PATCHES[bn]
    excl = set(base_excl)
    if k >= 19:
        if bn == "(6^_3_6,5,3)":
            excl.add(4)
        elif bn == "(6^_3_6,6,3)":
            excl.add(3)
    f_edges = [frozenset(E._edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))) for cyc in faces]
    p_edges_ord = [E._edge(P[i], P[i + 1]) for i in range(len(P) - 1)]
    p_edges = frozenset(p_edges_ord)
    chain_fi = [next(i for i, fe in enumerate(f_edges) if pe in fe) for pe in p_edges_ord]
    chain_sizes = [len(faces[fi]) for fi in chain_fi]
    fi_to_cidx = {fi: ci for ci, fi in enumerate(chain_fi)}

    all_nb = sorted(set().union(*f_edges) - p_edges)
    usable = [i for i in range(len(faces)) if i not in excl]
    det = []
    for mask in range(1 << len(usable)):
        Q = set(p_edges)
        for bit, fi in enumerate(usable):
            if (mask >> bit) & 1:
                Q ^= f_edges[fi]
        if E._is_simple_path(Q, P[0], P[-1]):
            det.append((frozenset(Q), len(Q) - (len(P) - 1)))

    out = []
    for ed in all_nb:
        om_e = frozenset(w for Q, w in det if ed not in Q)
        inc_all = [fi for fi, fe in enumerate(f_edges) if ed in fe]
        has_outer = (len(inc_all) == 1)
        inc_chain = tuple(sorted(fi_to_cidx[fi] for fi in inc_all if fi in fi_to_cidx))
        ear_only = (len(inc_chain) == 0)

        # 1. Exact feasible external 9-face modes in G - e0 for this specific edge ed
        if not has_outer:
            g9_modes = (None,)
        elif bn not in CPD.SF_PATCHES:
            g9_modes = ("332", "358")
        else:
            modes = []
            if sum(CPD.check_pair_minus_e0("(3,9,3)", bn, k, avoid_edge_in_c2=ed, require_glued_edge_in_c2=ed)) > 0:
                modes.append("332")
            else:
                if sum(CPD.check_pair_minus_e0("(3,9)", bn, k, avoid_edge_in_c2=ed, require_glued_edge_in_c2=ed, forbid_r2_0_maximality=True)) > 0:
                    modes.append("331")
            if sum(CPD.check_pair_minus_e0("(9,3,5)", bn, k, avoid_edge_in_c2=ed, require_glued_edge_in_c2=ed, forbid_r2_0_maximality=True)) > 0:
                modes.append("358")
            g9_modes = tuple(modes) if modes else (None,)

        # 2. Exact G - e0 disjointness (disj_t) and r2_pos==0 endpoint bitmask (r0_ends) of shift t vs exempt (e, ed)
        disj_t = set()
        r0_ends = {}
        if E.SF[e] and bn in CPD.SF_PATCHES:
            for tname, (pname, _, _) in PSEUDO_TYPES.items():
                if tname in ("(3)^3/2", "(3,5)^8/3") and nm in ("(3)^7/5", "(3)^4/3"):
                    disj_t.add(tname)
                    continue
                if tname == "(3)^7/5" and nm == "(3)^3/2":
                    disj_t.add(tname)
                    continue
                r2_0, r2_pos, emask = CPD.check_pair_minus_e0(pname, bn, k, avoid_edge_in_c2=ed, forbid_r2_0_maximality=True, return_ends=True)
                if r2_0 == 0 and r2_pos == 0:
                    disj_t.add(tname)
                elif r2_pos == 0 and tname != "(5)":
                    r0_ends[tname] = emask

        r0_items = tuple(sorted(r0_ends.items()))
        out.append((ed, om_e, g9_modes, frozenset(disj_t), r0_items, inc_chain, ear_only))
    return e, chain_sizes, out


def _worker_edge_task(task):
    e, om_e, g9, g9_modes, disj_t, r0_items, bbw_items = task
    r0_ends = dict(r0_items)
    r0_t = frozenset(r0_ends.keys())
    bad_by_w = {w: set(b) for w, b in bbw_items}
    v, sol = _run_one_ctx(
        _W_K, _W_CTX, e, om_e, g9,
        g9_modes_override=g9_modes, disj_t=disj_t, r0_t=r0_t, r0_ends=r0_ends, bad_by_w=bad_by_w,
    )
    return (e, om_e, g9_modes, disj_t, r0_items, bbw_items), (v, sol)


def solve_k_edges(k, D_k, g9_exempt=True, workers=None, on_step=None):
    """Solve STD and every distinct per-edge (e, om_e, g9_modes, disj_t, r0_items, bad_by_w) equivalence class
    for k in {17, 18}, enforcing exact G - e0 bad_by_w disjointness in Regime I, Regime II, and shift pools.
    Returns (std_val, std_sol, chain_sizes_by_e, edge_records) where edge_records is a list of
    (e, ed, om_e, g9_modes, disj_t, inc_chain, ear_only, val, sol)."""
    if workers is None:
        workers = min(os.cpu_count() or 1, 12)
    ctx = _build_k_context(k, D_k)
    std_val, std_sol = _run_one_ctx(k, ctx, None, None, g9_exempt=False)

    # Phase 0: exact G - e0 touched-vertex 3-connectivity map across all 33 patches for k
    rp_map = VWS.build_bad_by_w_map((k,), workers=workers)

    # Phase 1: parallel per-edge G - e0 metadata across all 39 clusters
    meta_args = [(k, D_k, e) for e in range(E.N)]
    if workers <= 1:
        meta_res = [_edge_e0_meta_for_cluster(a) for a in meta_args]
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            meta_res = list(pool.map(_edge_e0_meta_for_cluster, meta_args))

    chain_sizes_by_e = {}
    all_edge_meta = []
    unique_keys = {}
    for e, csz, erecs in meta_res:
        chain_sizes_by_e[e] = csz
        bn = E.base_name(E.NAMES[e])
        for ed, om_e, g9_modes, disj_t, r0_items, inc_chain, ear_only in erecs:
            eff_g9 = g9_modes if g9_exempt else (None,)
            if bn in VWS.PATCHES_33:
                bbw_items = VWS.build_bad_by_w_for_edge(
                    E.NAMES[e], ed, om_e, rp_map.get((k, bn, ed), {}), allow_upper_u=(k <= 18)
                )
            else:
                bbw_items = tuple((w, ()) for w in sorted(om_e))
            key = (e, om_e, eff_g9, disj_t, r0_items, bbw_items)
            unique_keys[key] = (e, om_e, g9_exempt, eff_g9, disj_t, r0_items, bbw_items)
            all_edge_meta.append((e, ed, om_e, eff_g9, disj_t, r0_items, bbw_items, inc_chain, ear_only))

    # Phase 2: parallel MILP solve over unique (e, om_e, g9_modes, disj_t, r0_items, bbw_items) keys
    solved = {}
    if workers <= 1:
        for key, task in unique_keys.items():
            e, om_e, g9, gm, dt, r0i, bbw_i = task
            r0e = dict(r0i)
            bbw = {w: set(b) for w, b in bbw_i}
            solved[key] = _run_one_ctx(k, ctx, e, om_e, g9, g9_modes_override=gm, disj_t=dt, r0_t=frozenset(r0e), r0_ends=r0e, bad_by_w=bbw)
            if on_step:
                on_step(f"k={k} {E.NAMES[e]} ({len(solved)}/{len(unique_keys)})")
    else:
        with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(k, D_k)) as pool:
            futs = [pool.submit(_worker_edge_task, task) for task in unique_keys.values()]
            for fut in as_completed(futs):
                key, vs = fut.result()
                solved[key] = vs
                if on_step:
                    on_step(f"k={k} {E.NAMES[key[0]]} ({len(solved)}/{len(unique_keys)})")

    edge_records = []
    for e, ed, om_e, eff_g9, disj_t, r0_items, bbw_items, inc_chain, ear_only in all_edge_meta:
        v, sol = solved[(e, om_e, eff_g9, disj_t, r0_items, bbw_items)]
        edge_records.append((e, ed, om_e, eff_g9, disj_t, inc_chain, ear_only, v, sol))
    return std_val, std_sol, chain_sizes_by_e, edge_records


def solve_k_variants(k, D_k, g9_exempt=False, g9_flags=None, e0_meta=None, workers=None, on_step=None):
    """Solve STD and all degraded variants (e, j) for k in {17, 18}.
    If e0_meta is None, computes exact per-variant G - e0 g9_modes and shift-vs-exempt disjointness.
    Returns (std_val, std_sol, per_variant_dict) where per_variant_dict[(e, j)] = (val, sol)."""
    ctx = _build_k_context(k, D_k)
    if e0_meta is None:
        e0_meta = build_variant_e0_meta(k, D_k)
    std_val, std_sol = _run_one_ctx(k, ctx, None, None, g9_exempt=False)
    if on_step:
        on_step(f"k={k} (g9={g9_exempt}) base")
    tasks = []
    for e in range(E.N):
        for j in range(len(E.VARIANTS_LE18[e])):
            g9 = g9_flags[(e, j)] if g9_flags is not None else g9_exempt
            g9_modes, disj_t = e0_meta[(e, j)]
            tasks.append((e, j, g9, g9_modes, disj_t))
    results = {}
    if workers is None:
        workers = min(os.cpu_count() or 1, 12)
    if workers <= 1:
        for e, j, g9, g9_modes, disj_t in tasks:
            v, sol = _run_one_ctx(k, ctx, e, E.VARIANTS_LE18[e][j], g9, g9_modes_override=g9_modes, disj_t=disj_t)
            results[(e, j)] = (v, sol)
            if on_step:
                on_step(f"k={k} (g9={g9}) {E.NAMES[e]}*{j}")
    else:
        with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(k, D_k)) as pool:
            futs = [pool.submit(_worker_task, t) for t in tasks]
            for fut in as_completed(futs):
                e, j, v, sol = fut.result()
                results[(e, j)] = (v, sol)
                if on_step:
                    on_step(f"k={k} (g9={g9_exempt}) {E.NAMES[e]}*{j}")
    return std_val, std_sol, results


def solve_k_shift(k, D_k, mode="std", g9_exempt=False, on_step=None, workers=None):
    if mode == "std":
        ctx = _build_k_context(k, D_k)
        v, sol = _run_one_ctx(k, ctx, None, None, g9_exempt=False)
        if on_step:
            on_step(f"k={k} {mode} (g9={g9_exempt}) base")
        return v, "none", sol
    std_val, std_sol, results = solve_k_variants(k, D_k, g9_exempt=g9_exempt, workers=workers, on_step=on_step)
    best, who, bsol = std_val, "none", std_sol
    for e in range(E.N):
        for j, om_e in enumerate(E.VARIANTS_LE18[e]):
            v, sol = results[(e, j)]
            if v > best + 1e-9:
                best, who, bsol = v, f"{E.NAMES[e]}*{j}(M'={max(om_e)})", sol
    return best, who, bsol


if __name__ == "__main__":
    import argparse
    _tools = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "tools"))
    if _tools not in sys.path:
        sys.path.insert(0, _tools)
    from discord_progress import DiscordProgress

    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 12))
    args = ap.parse_args()

    nvar = sum(len(v) for v in E.VARIANTS_LE18)
    total_steps = 2 * (1 + 2 * (1 + nvar))
    done_steps = 0
    lines = []
    with DiscordProgress(f"test_single_shift (k=17,18; {args.jobs} workers)", total=total_steps, detail="Building D_k(T) sets...", unit="variants") as dp:
        D = build_D_sets((17, 18))

        def step(msg):
            global done_steps
            done_steps += 1
            dp.update(done_steps, detail=msg)

        for k in (17, 18):
            s, _, ssol = solve_k_shift(k, D[k], "std", g9_exempt=False, on_step=step, workers=args.jobs)
            x0, w0, xsol0 = solve_k_shift(k, D[k], "exempt", g9_exempt=False, on_step=step, workers=args.jobs)
            x1, w1, xsol1 = solve_k_shift(k, D[k], "exempt", g9_exempt=True, on_step=step, workers=args.jobs)
            print(f"k={k} (target {k-4}): STD           ={s:.3f} ({4-k+s:+.2f}) {ssol if 4-k+s>1e-6 else 'OK'}", flush=True)
            print(f"                  EX(g9_ex=False)={x0:.3f} ({4-k+x0:+.2f}) {w0} {xsol0 if 4-k+x0>1e-6 else 'OK'}", flush=True)
            print(f"                  EX(g9_ex=True) ={x1:.3f} ({4-k+x1:+.2f}) {w1} {xsol1 if 4-k+x1>1e-6 else 'OK'}", flush=True)
            lines.append(f"k={k}: STD={4-k+s:+.2f}, EX0={4-k+x0:+.2f}, EX1={4-k+x1:+.2f}")
        dp.finish(" | ".join(lines), ok=True)
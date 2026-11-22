#!/usr/bin/env python3
"""
test_single_shift.py - Test k in {17, 18} (std & exempt) with ZERO PSEUDO_M,
using ONLY the exact 0-survivor D_k(T) sets computed by check_pseudo_disjoint.py
and the Single-Pseudocluster Shift (Lemma 3.4(2) + Lemma 4.2 on C_rem).
"""
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

import ilps_e2c as E
import check_pseudo_disjoint as CPD

# Ensure pseudo=False (literal Lemma 4.1 M values everywhere)
E.USE_PSEUDO = False

PSEUDO_TYPES = {
    "(3)^3/2": ("(3,9)", frozenset({0, 1, 6, 7})),
    "(3)^7/5": ("(3,10)", frozenset({0, 1, 7, 8})),
    "(3,5)^8/3": ("(9,3,5)", frozenset({0, 1, 2, 3, 5, 6, 7})),
}

def expand_sf_names(base_set):
    """Map base cluster names in SF_PATCHES to all matching entries in E.NAMES (incl. (5,9,3,5^3))."""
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
        for tname, (pname, _) in PSEUDO_TYPES.items():
            ok_base = set()
            for c2 in CPD.SF_PATCHES:
                s = CPD.check_pair(pname, c2, [k])[k]
                if not s["r2_0"] and not s["r2_pos"]:
                    ok_base.add(c2)
            D[k][tname] = expand_sf_names(ok_base)
    return D

def solve_k_shift(k, D_k, mode="std"):
    n = E.N + 1
    c = np.zeros(n)
    for i, cd in enumerate(E.CD): c[i] = -float(cd[6])
    c[E.N] = -1 / 3
    integ = np.ones(n, dtype=int)
    M_list, om_list = zip(*(E.M_and_omega(i, k) for i in range(E.N)))
    gap = 32 - k
    cap = gap // 6
    bt = np.zeros(n)
    for i in E.BETA: bt[i] = 1.0
    cnt_F = np.array([1.0 if E.SF[i] else 0.0 for i in range(E.N)] + [0.0])
    Mv_F = np.array([float(M_list[i]) if E.SF[i] else 0.0 for i in range(E.N)] + [0.0])
    p_row = np.array([float(cd[1]) for cd in E.CD] + [1.0])

    # Precompute indicator & M vectors for each D_k(T)
    D_cnt = {t: np.array([1.0 if E.NAMES[i] in D_k[t] else 0.0 for i in range(E.N)] + [0.0]) for t in PSEUDO_TYPES}
    D_M = {t: np.array([float(M_list[i]) if E.NAMES[i] in D_k[t] else 0.0 for i in range(E.N)] + [0.0]) for t in PSEUDO_TYPES}

    def run_one(e, om_e):
        ub_base = np.full(n, np.inf); lb_base = np.zeros(n)
        for i in range(E.N):
            if E.hits_om(om_list[i], k): ub_base[i] = 0
        if e is not None:
            if E.hits_om(om_e, k): return -np.inf, None
            if ub_base[e] == 0:
                if not E.hits_om(om_list[e], k): return -np.inf, None
                ub_base[e] = 1
            lb_base[e] = 1

        ea = 1 if (e is not None and E.SF[e]) else 0
        eb = 1 if (e is not None and e in E.BETA) else 0
        Me = Mv_F[e] if e is not None else 0.0
        best, bsol = (E.lemma57(k), {"lemma57": True}) if e is None else (-np.inf, None)

        # Branch over the 8 presence patterns of non-exempt {(3)^3/2, (3)^7/5, (3,5)^8/3}
        ptypes = list(PSEUDO_TYPES.keys())
        for mask in range(8):
            present = [ptypes[b] for b in range(3) if (mask >> b) & 1]
            rows = [p_row]; lo = [float(k)]; hi = [float(k)]
            for b, t in enumerate(ptypes):
                sh = 1 if (e is not None and E.NAMES[e] == t) else 0
                rows.append(E.row({t: 1}))
                if (mask >> b) & 1:
                    lo.append(1.0 + sh); hi.append(np.inf)
                else:
                    lo.append(float(sh)); hi.append(float(sh))

            # For each present pseudocluster T, split C_rem size into {0, 1, >=2}
            # (At most 3 present -> <= 27 micro-branches, mostly pruned immediately)
            def rec_shift(idx, cur_r, cur_l, cur_h, cur_ub):
                nonlocal best, bsol
                if idx == len(present):
                    # Solve standard Regime I' (if e is not None) + Regime II (Cor. 4.5(2))
                    if e is not None:
                        for sb in range(cap + 1):
                            bvals = {6 * j for j in range(sb + 1)}
                            if eb and 6 in om_e: bvals |= {b + 6 for b in bvals}
                            if ea and any((k + w0 + b) in E.POW for w0 in om_e for b in bvals): continue
                            ub1 = cur_ub.copy()
                            for i in range(E.N):
                                if not E.SF[i]: continue
                                om0 = om_e if ea else frozenset({0})
                                if any((k + w0 + w1 + b) in E.POW for w0 in om0 for w1 in om_list[i] for b in bvals):
                                    ub1[i] = min(ub1[i], 1.0 if i == e else 0.0)
                            sb_hi = np.inf if sb == cap else sb + eb
                            r = milp(c, integrality=integ,
                                     constraints=LinearConstraint(np.array(cur_r + [cnt_F, bt]), cur_l + [-np.inf, sb + eb], cur_h + [1.0 + ea, sb_hi]),
                                     bounds=Bounds(lb_base, ub1))
                            if r.success and -r.fun > best: best, bsol = -r.fun, E.fmt_sol(r.x)
                    for sb in range(cap + 1):
                        rem = gap - 6 * sb
                        w_eff = (max((w for w in om_e if w <= rem), default=0) if ea else (6 if (eb and 6 in om_e and 6 <= rem) else 0)) if e is not None else 0
                        rhs_M = rem - 1 - w_eff
                        if rhs_M < 0: continue
                        sb_hi = np.inf if sb == cap else sb + eb
                        r = milp(c, integrality=integ,
                                 constraints=LinearConstraint(np.array(cur_r + [cnt_F, Mv_F, bt]), cur_l + [2.0 + ea, -np.inf, sb + eb], cur_h + [np.inf, rhs_M + Me * ea, sb_hi]),
                                 bounds=Bounds(lb_base, cur_ub))
                        if r.success and -r.fun > best: best, bsol = -r.fun, E.fmt_sol(r.x)
                    return

                t = present[idx]
                _, om_t = PSEUDO_TYPES[t]
                w1 = max(om_t)
                e_in_D = (e is not None and E.NAMES[e] in D_k[t])
                e_is_t = (e is not None and E.NAMES[e] == t)
                t_in_D = (t in D_k[t])
                # Offset on D_cnt / D_M for exempt e and the chosen copy c1 of type t
                sh_cnt = (1 if e_in_D else 0) + (1 if t_in_D else 0)
                sh_M = (M_list[e] if e_in_D else 0) + (M_list[E.IDX[t]] if t_in_D else 0)
                om_e_eff = om_e if e_in_D else frozenset({0})
                w0 = max((w for w in om_e_eff if w1 + w <= gap), default=0)

                # If hat(c1) + exempt c0 alone already closes 32-cycle, prune entire branch
                if e_in_D and any((k + wa + wb) in E.POW for wa in om_t for wb in om_e):
                    return

                # Branch A: |C_rem| == 0
                rec_shift(idx + 1, cur_r + [D_cnt[t]], cur_l + [float(sh_cnt)], cur_h + [float(sh_cnt)], cur_ub)

                # Branch B: |C_rem| == 1 (forbid any c2 in D_k(T) whose Omega + om_t + om_e_eff hits 32)
                ub_b = cur_ub.copy()
                for i in range(E.N):
                    if E.NAMES[i] not in D_k[t]: continue
                    if any((k + wa + wb + wc) in E.POW for wa in om_t for wb in om_list[i] for wc in om_e_eff):
                        keep = (1 if (e is not None and i == e) else 0) + (1 if E.NAMES[i] == t else 0)
                        ub_b[i] = min(ub_b[i], float(keep))
                rec_shift(idx + 1, cur_r + [D_cnt[t]], cur_l + [1.0 + sh_cnt], cur_h + [1.0 + sh_cnt], ub_b)

                # Branch C: |C_rem| >= 2 -> Lemma 4.2 full interval [0, L_rem]
                rhs_rem = gap - 1 - w1 - w0
                if rhs_rem >= 2:
                    rec_shift(idx + 1,
                              cur_r + [D_cnt[t], D_M[t]],
                              cur_l + [2.0 + sh_cnt, -np.inf],
                              cur_h + [np.inf, float(rhs_rem + sh_M)],
                              cur_ub)

            rec_shift(0, rows, lo, hi, ub_base)
        return best, bsol

    best, who, bsol = -np.inf, "none", None
    v, sol = run_one(None, None)
    if v > best: best, who, bsol = v, "none", sol
    if mode != "std":
        for e in range(E.N):
            for j, om_e in enumerate(E.VARIANTS_LE18[e]):
                v, sol = run_one(e, om_e)
                if v > best + 1e-9:
                    best, who, bsol = v, f"{E.NAMES[e]}*{j}(M'={max(om_e)})", sol
    return best, who, bsol

if __name__ == "__main__":
    D = build_D_sets((17, 18))
    for k in (17, 18):
        s, _, ssol = solve_k_shift(k, D[k], "std")
        x, w, xsol = solve_k_shift(k, D[k], "exempt")
        print(f"k={k} (target {k-4}): STD={s:.3f} ({4-k+s:+.2f}) {ssol if 4-k+s>1e-6 else 'OK'}")
        print(f"                  EX ={x:.3f} ({4-k+x:+.2f}) {w} {xsol if 4-k+x>1e-6 else 'OK'}")
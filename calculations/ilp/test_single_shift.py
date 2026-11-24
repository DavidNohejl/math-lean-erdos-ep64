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
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

import ilps_e2c as E
import check_pseudo_disjoint as CPD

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


def _build_k_context(k, D_k):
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
    # Sub-cluster (3) inside (3,5)^7/3: by Lemma 5.4(3b), the 3-face t of (3,5)^7/3 is incident
    # only to (f, 5-face, >=10-face), so by cubicity V(t) is vertex-disjoint from (3,9) even if
    # the 5-face touches the 9-face off \partial f. Thus each (3,5)^7/3 contributes a disjoint
    # {0, 1} sub-cluster (M_sub = 1) to C_rem for (3)^3/2.
    idx_35_73 = E.IDX["(3,5)^7/3"]
    if "(3,5)^7/3" not in D_k["(3)^3/2"]:
        D_cnt["(3)^3/2"][idx_35_73] = 1.0
        D_M["(3)^3/2"][idx_35_73] = 1.0
    # Symmetrically, the 3-face t of (3,5)^8/3 is incident only to (f, 5-face, 9-face), so by cubicity
    # V(t) is vertex-disjoint from (3,10) (every vertex of (3,10) touches a 10-face or a distinct 3-face).
    # Thus each (3,5)^8/3 contributes a disjoint {0, 1} sub-cluster (M_sub = 1) to C_rem for (3)^7/5.
    idx_35_83 = E.IDX["(3,5)^8/3"]
    if "(3,5)^8/3" not in D_k["(3)^7/5"]:
        D_cnt["(3)^7/5"][idx_35_83] = 1.0
        D_M["(3)^7/5"][idx_35_83] = 1.0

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
    # This holds for:
    #   - (3)^7/5, (3)^4/3, (3,5)^7/3: by definition (Lemma 5.4(1b,3b)), their 3-face is not adjacent to a 9-face;
    #   - (3,5^3), (3,6), (3,5,3): adjoining a 9-face to their 3-face gives (9,3,5^3), (9,3,6), (9,3,5,3) in S_all,
    #     contradicting Pi_f-maximality;
    #   - every cluster in D_k["(3)^3/2"]: exhaustively verified disjoint from (3,9) (all 17 entries carry a 3-face on \partial f).
    _m9_2_forb = {"(3)^7/5", "(3)^4/3", "(3,5)^7/3", "(3,5^3)", "(3,6)", "(3,5,3)"}
    other_sf = {
        E.NAMES[i]: 1
        for i in range(E.N)
        if E.SF[i]
        and E.NAMES[i] not in d9_dict
        and 1 in om_list[i]
        and (E.NAMES[i] in D_k["(3)^3/2"] or E.NAMES[i] in _m9_2_forb)
    }
    return (n, c, integ, M_list, om_list, gap, cap, bt, cnt_F, Mv_F, p_row, D_k, D_cnt, D_M, d9_dict, other_sf)


def _run_one_ctx(k, ctx, e, om_e, g9_exempt=False):
    n, c, integ, M_list, om_list, gap, cap, bt, cnt_F, Mv_F, p_row, D_k, D_cnt, D_M, d9_dict, other_sf = ctx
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

    # 9-face counting bound (Cor. 2.3(5) + Lemma 2.2(3))
    if e is None:
        sh9 = 0
    elif E.NAMES[e] in d9_dict or g9_exempt:
        sh9 = 2
    else:
        sh9 = 0
    sh_other = 1 if (e is not None and E.NAMES[e] in other_sf) else 0

    m9_branches = [[(E.row(d9_dict), -np.inf, 2.0 + sh9)]]
    if k == 17:
        m9_branches.append([
            (E.row(d9_dict), -np.inf, 4.0 + sh9),
            (E.row(other_sf), -np.inf, float(sh_other)),
        ])

    ptypes = list(PSEUDO_TYPES.keys())
    # When g9_exempt is True, the single edge e0 can degrade at most ONE external 9-face g9_bad,
    # which by Pi_f-maximality (else (3,9,3,5) in S_all) can affect EITHER up to two (3)^3/2
    # ("332") OR at most one (3,5)^8/3 ("358"), never both simultaneously.
    g9_modes = ("332", "358") if g9_exempt else (None,)
    for g9_mode in g9_modes:
        for m9_extra in m9_branches:
            for mask in range(1 << len(ptypes)):
                present = [ptypes[b] for b in range(len(ptypes)) if (mask >> b) & 1]
                rows = [p_row] + [r for r, _, _ in m9_extra]
                lo = [float(k)] + [l for _, l, _ in m9_extra]
                hi = [float(k)] + [h for _, _, h in m9_extra]
                for b, t in enumerate(ptypes):
                    sh = 1 if (e is not None and E.NAMES[e] == t) else 0
                    if g9_mode == "332" and t == "(3)^3/2":
                        sh = max(sh, 2)
                    elif g9_mode == "358" and t == "(3,5)^8/3":
                        sh = max(sh, 1)
                    rows.append(E.row({t: 1}))
                    if (mask >> b) & 1:
                        lo.append(1.0 + sh)
                        hi.append(np.inf)
                    else:
                        lo.append(0.0)
                        hi.append(float(sh))

                def rec_shift(idx, cur_r, cur_l, cur_h, cur_ub):
                    nonlocal best, bsol
                    if idx == len(present):
                        if e is not None:
                            for sb in range(cap + 1):
                                bvals = {6 * j for j in range(sb + 1)}
                                if eb and 6 in om_e:
                                    bvals |= {b + 6 for b in bvals}
                                if ea and any((k + w0 + b) in E.POW for w0 in om_e for b in bvals):
                                    continue
                                ub1 = cur_ub.copy()
                                for i in range(E.N):
                                    if not E.SF[i]:
                                        continue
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
                            w_eff = (
                                (max((w for w in om_e if w <= rem), default=0) if ea else (6 if (eb and 6 in om_e and 6 <= rem) else 0))
                                if e is not None
                                else 0
                            )
                            rhs_M = rem - 1 - w_eff
                            if rhs_M < 0:
                                continue
                            sb_hi = np.inf if sb == cap else sb + eb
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
                        return

                    t = present[idx]
                    _, om_t, _ = PSEUDO_TYPES[t]
                    w1 = max(om_t)
                    e_in_D = e is not None and D_cnt[t][e] > 0
                    t_in_D = D_cnt[t][E.IDX[t]] > 0
                    sh_cnt = (1 if e_in_D else 0) + (1 if t_in_D else 0)
                    sh_M = (D_M[t][e] if e_in_D else 0.0) + (D_M[t][E.IDX[t]] if t_in_D else 0.0)
                    # Soundness in exempt mode: e contains e0, so a dyadic cycle ruling out V(t) \cap V(e) != \emptyset
                    # could pass through e0. Exclude e from C_rem (via sh_cnt/sh_M) and NEVER combine om_e with om_t.
                    # Every cluster in {t} U C_rem is non-exempt (avoids e0), so check_pair + Lemma 3.4(2) apply verbatim.

                    # Branch A: |C_rem| == 0
                    rec_shift(idx + 1, cur_r + [D_cnt[t]], cur_l + [float(sh_cnt)], cur_h + [float(sh_cnt)], cur_ub)

                    # Branch B: |C_rem| == 1
                    ub_b = cur_ub.copy()
                    for i in range(E.N):
                        if D_cnt[t][i] == 0:
                            continue
                        om_i = om_list[i] if E.NAMES[i] in D_k[t] else frozenset({0, 1})
                        if any((k + wa + wb) in E.POW for wa in om_t for wb in om_i):
                            keep = (1 if (e is not None and i == e) else 0) + (1 if E.NAMES[i] == t else 0)
                            ub_b[i] = min(ub_b[i], float(keep))
                    rec_shift(idx + 1, cur_r + [D_cnt[t]], cur_l + [1.0 + sh_cnt], cur_h + [1.0 + sh_cnt], ub_b)

                    # Branch C: |C_rem| >= 2
                    rhs_rem = gap - 1 - w1
                    if rhs_rem >= 2:
                        rec_shift(
                            idx + 1,
                            cur_r + [D_cnt[t], D_M[t]],
                            cur_l + [2.0 + sh_cnt, -np.inf],
                            cur_h + [np.inf, float(rhs_rem + sh_M)],
                            cur_ub,
                        )

                rec_shift(0, rows, lo, hi, ub_base)
    return best, bsol


_W_K = None
_W_CTX = None


def _init_worker(k, D_k):
    global _W_K, _W_CTX
    _W_K = k
    _W_CTX = _build_k_context(k, D_k)


def _worker_task(ejg):
    e, j, g9 = ejg
    om_e = E.VARIANTS_LE18[e][j]
    v, sol = _run_one_ctx(_W_K, _W_CTX, e, om_e, g9)
    return e, j, v, sol


def solve_k_variants(k, D_k, g9_exempt=False, g9_flags=None, workers=None, on_step=None):
    """Solve STD and all degraded variants (e, j) for k in {17, 18}.
    If g9_flags dict {(e, j): bool} is given, it overrides g9_exempt per variant.
    Returns (std_val, std_sol, per_variant_dict) where per_variant_dict[(e, j)] = (val, sol)."""
    ctx = _build_k_context(k, D_k)
    std_val, std_sol = _run_one_ctx(k, ctx, None, None, g9_exempt=False)
    if on_step:
        on_step(f"k={k} (g9={g9_exempt}) base")
    tasks = [
        (e, j, g9_flags[(e, j)] if g9_flags is not None else g9_exempt)
        for e in range(E.N)
        for j in range(len(E.VARIANTS_LE18[e]))
    ]
    results = {}
    if workers is None:
        workers = min(os.cpu_count() or 1, 12)
    if workers <= 1:
        for e, j, g9 in tasks:
            v, sol = _run_one_ctx(k, ctx, e, E.VARIANTS_LE18[e][j], g9)
            results[(e, j)] = (v, sol)
            if on_step:
                on_step(f"k={k} (g9={g9}) {E.NAMES[e]}*{j}")
    else:
        with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(k, D_k)) as pool:
            futs = [pool.submit(_worker_task, ejg) for ejg in tasks]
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
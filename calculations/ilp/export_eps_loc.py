#!/usr/bin/env python3
r"""
export_eps_loc.py - Regenerate calculations/rooted/eps_loc.json with exact degraded excess bounds.

Computes exact degraded excess eps = max(0, 4 - k + total*(f)) for every surviving
(k, cluster, edge-variant) across k in [14, 71] \ {16, 32, 64}, and maps every
non-base edge producing that variant to its chain face indices along \partial f.

Modes:
  - Default (--zero-pseudo): ZERO PSEUDO_M everywhere. Uses ilps_e2c (USE_PSEUDO=False,
    including the exact (3)^7/5 single-shift closure at k=19) for k not in {17, 18}, and
    parallel test_single_shift (with conservative g9_exempt=True, or --no-g9-exempt) for k in {17, 18}.
  - --legacy-pseudo: runs ilps_e2c.py with USE_PSEUDO=True across all k.

Usage:
    python calculations/ilp/export_eps_loc.py --dry-run          # zero-PSEUDO_M summary
    python calculations/ilp/export_eps_loc.py                    # write zero-PSEUDO_M eps_loc.json
    python calculations/ilp/export_eps_loc.py --legacy-pseudo    # write legacy USE_PSEUDO=True eps_loc.json
"""
import argparse
import json
import os
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTED = os.path.abspath(os.path.join(HERE, "..", "rooted"))
TOOLS = os.path.abspath(os.path.join(HERE, "..", "..", "tools"))
sys.path.insert(0, HERE)
sys.path.insert(0, TOOLS)

import ilps_e2c as E
from discord_progress import DiscordProgress


def chain_faces_and_edge_locs(name, allow_upper_u=True):
    r"""Return (chain_sizes, variant_list_with_locs) for cluster `name`.

    chain_sizes: ordered list of face sizes along P[0]->...->P[-1] on \partial f.
    variant_list_with_locs: list of (om_frozenset, chain_locs, ear_only) aligned with
    ilps_e2c.compute_degraded_variants(name, allow_upper_u).
      - chain_locs: sorted list of sorted chain-index tuples (each in 0..len(chain)-1)
        for every non-base edge producing `om` that lies on at least one chain face.
      - ear_only: True if some non-base edge producing `om` lies ONLY on non-chain (ear/cap) faces.
    """
    bn = E.base_name(name)
    P, faces, base_excl = E.PSEUDO_PATCHES[name] if (E.USE_PSEUDO and name in E.PSEUDO_PATCHES) else E.PATCHES[bn]
    excl = set(base_excl)
    if not allow_upper_u:
        if bn == "(6^_3_6,5,3)":
            excl.add(4)
        elif bn == "(6^_3_6,6,3)":
            excl.add(3)

    f_edges = [frozenset(E._edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))) for cyc in faces]
    p_edges_ordered = [E._edge(P[i], P[i + 1]) for i in range(len(P) - 1)]
    p_edges = frozenset(p_edges_ordered)

    # Identify ordered chain faces along P[0]->...->P[-1]
    chain_fi = []
    for pe in p_edges_ordered:
        fi = next(i for i, fe in enumerate(f_edges) if pe in fe)
        chain_fi.append(fi)
    chain_sizes = [len(faces[fi]) for fi in chain_fi]
    fi_to_cidx = {fi: ci for ci, fi in enumerate(chain_fi)}

    # Exact detour computation matching ilps_e2c.compute_degraded_variants
    all_nonbase = set().union(*f_edges) - p_edges
    usable = [i for i in range(len(faces)) if i not in excl]
    detours = []
    s, t = P[0], P[-1]
    base_len = len(P) - 1
    for mask in range(1 << len(usable)):
        Q = set(p_edges)
        for bit, fi in enumerate(usable):
            if (mask >> bit) & 1:
                Q ^= f_edges[fi]
        if E._is_simple_path(Q, s, t):
            detours.append((frozenset(Q), len(Q) - base_len))

    by_om = {}
    for e in sorted(all_nonbase):
        om = frozenset(w for Q, w in detours if e not in Q)
        inc_all = [fi for fi, fe in enumerate(f_edges) if e in fe]
        inc_chain = sorted(fi_to_cidx[fi] for fi in inc_all if fi in fi_to_cidx)
        rec = by_om.setdefault(om, {"locs": set(), "ear_only": False, "has_outer": False})
        if len(inc_all) == 1:
            rec["has_outer"] = True
        if inc_chain:
            rec["locs"].add(tuple(inc_chain))
        else:
            rec["ear_only"] = True

    variants = sorted(by_om.keys(), key=lambda om: (max(om), sorted(om)))
    out = []
    for om in variants:
        locs = [list(t) for t in sorted(by_om[om]["locs"])]
        out.append((om, locs, by_om[om]["ear_only"], by_om[om]["has_outer"]))
    return chain_sizes, out


def _fmt_entry(k, name, j, chain_sizes, locs, ear_only, ch):
    eps_fr = Fr(ch).limit_denominator(60)
    return {
        "k": k,
        "sizes": chain_sizes,
        "base": name,
        "name": f"{name}*v{j}",
        "eps": f"{eps_fr.numerator}/{eps_fr.denominator}" if eps_fr.denominator != 1 else str(eps_fr.numerator),
        "pseudo": bool(E.USE_PSEUDO and name in E.PSEUDO_PATCHES),
        "locs": locs,
        "ear_only": ear_only,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--legacy-pseudo", action="store_true", help="use ilps_e2c with USE_PSEUDO=True (legacy mode)")
    ap.add_argument("--no-g9-exempt", action="store_true", help="in zero-pseudo mode, use g9_exempt=False for k=17,18")
    ap.add_argument("--jobs", type=int, default=min(os.cpu_count() or 1, 12), help="worker processes for k=17,18")
    ap.add_argument("--out", default=os.path.join(ROOTED, "eps_loc.json"))
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()

    zero_pseudo = not args.legacy_pseudo
    g9_exempt = not args.no_g9_exempt
    E.USE_PSEUDO = args.legacy_pseudo
    E.VARIANTS_LE18 = [E.compute_degraded_variants(n, allow_upper_u=True) for n in E.NAMES]
    E.VARIANTS_GE19 = [E.compute_degraded_variants(n, allow_upper_u=False) for n in E.NAMES]

    geom_le18 = [chain_faces_and_edge_locs(n, allow_upper_u=True) for n in E.NAMES]
    geom_ge19 = [chain_faces_and_edge_locs(n, allow_upper_u=False) for n in E.NAMES]

    ks = [k for k in range(14, 72) if k not in E.POW]
    entries = []
    mode_tag = f"zero-PSEUDO_M (g9_ex={g9_exempt})" if zero_pseudo else "legacy USE_PSEUDO=True"

    D_shift = None
    if zero_pseudo:
        import test_single_shift as T
        D_shift = T.build_D_sets((17, 18))

    with DiscordProgress(f"export_eps_loc ({mode_tag})", total=len(ks), unit="k-values") as dp:
        for idx, k in enumerate(ks, 1):
            gtable = geom_le18 if k <= 18 else geom_ge19
            if zero_pseudo and k in (17, 18):
                # Exact per-edge G - e0 solver: each non-base edge ed of e gets its own tight
                # (g9_modes, disj_t), then surviving edges are grouped by (om_e, eps_fr) into compact entries.
                std_v, _, chain_sizes_by_e, edge_recs = T.solve_k_edges(k, D_shift[k], g9_exempt=g9_exempt, workers=args.jobs)
                assert 4 - k + std_v <= 1e-6, f"STD failed at k={k}: {4 - k + std_v}"
                by_e = {}
                for e, ed, om_e, eff_g9, disj_t, inc_chain, ear_only, v, _ in edge_recs:
                    ch = 4 - k + v
                    if ch <= 1e-6:
                        continue
                    eps_fr = Fr(ch).limit_denominator(60)
                    by_e.setdefault(e, {}).setdefault((om_e, eps_fr), {"locs": set(), "ear_only": False})
                    rec = by_e[e][(om_e, eps_fr)]
                    if ear_only:
                        rec["ear_only"] = True
                    else:
                        rec["locs"].add(inc_chain)
                for e in sorted(by_e):
                    name = E.NAMES[e]
                    chain_sizes = chain_sizes_by_e[e]
                    # Index variants stably by (om_e, -eps_fr)
                    keys = sorted(by_e[e].keys(), key=lambda x: (max(x[0]), sorted(x[0]), -x[1]))
                    for j, (om_e, eps_fr) in enumerate(keys):
                        rec = by_e[e][(om_e, eps_fr)]
                        locs = [list(t) for t in sorted(rec["locs"])]
                        entries.append(_fmt_entry(k, name, j, chain_sizes, locs, rec["ear_only"], float(eps_fr)))
            else:
                for e in range(E.N):
                    name = E.NAMES[e]
                    chain_sizes, vlist = gtable[e]
                    for j, (om_e, locs, ear_only, _) in enumerate(vlist):
                        if k in (17, 18):
                            scs = E.subcases()
                        elif k == 19:
                            scs = E.k19_branches(e, om_e)
                        else:
                            scs = [None]
                        best = max((E.solve(k, sc, e, om_e)[0] for sc in scs), default=-1e9)
                        ch = 4 - k + best
                        if ch > 1e-6:
                            entries.append(_fmt_entry(k, name, j, chain_sizes, locs, ear_only, ch))
            dp.update(idx, detail=f"k={k} | {len(entries)} surviving entries so far")
        dp.finish(f"Exported {len(entries)} entries ({mode_tag})", ok=True)

    by_k = {}
    for d in entries:
        by_k.setdefault(d["k"], []).append(d)
    print(f"=== export_eps_loc ({mode_tag}) ===")
    print(f"Total entries: {len(entries)}")
    for k in sorted(by_k):
        mx = max(Fr(d["eps"]) for d in by_k[k])
        ear_cnt = sum(1 for d in by_k[k] if d["ear_only"])
        print(f"  k={k:2d}: {len(by_k[k]):2d} entries, max eps = {mx} ({float(mx):.4f}), ear_only={ear_cnt}")
        top = sorted(by_k[k], key=lambda d: (-Fr(d["eps"]), d["name"]))[:8]
        for d in top:
            print(f"    {d['name']:24s} eps={d['eps']:5s} locs={d['locs']} ear_only={d['ear_only']}")

    if not args.dry_run:
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(entries, f, indent=2)
            f.write("\n")
        print(f"Wrote {args.out}")


if __name__ == "__main__":
    main()

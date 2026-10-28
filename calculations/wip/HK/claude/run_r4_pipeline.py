#!/usr/bin/env python3
"""
run_r4_pipeline.py - Full 2-stage workflow:
  Stage 1: Generates R=3 specs via mkpatch.write_spec for cluster (5,3,9,3,5),
           runs grow_root, scores all leaves with ub_leaf.py, and reproduces your R=3 table.
  Stage 2: Takes ONLY the leaves scoring >= 8 on the 4 failing edges (2,5), (6,7), (8,9), (3,11),
           converts each leaf into a new grow_root spec at R=4 where ONLY the boundary edges
           of 7-, 9-, and 10-faces are expandable, runs grow_root, and re-scores with ub_leaf.py!
"""
import os, sys, subprocess
from fractions import Fraction as Fr

# Ensure imports work whether run from HK/ or HK/claude/
sys.path.insert(0, '.')
sys.path.insert(0, './claude')

import calculations.wip.HK.claude.mkpatch as mkpatch
from calculations.wip.HK.claude.score_leaf import parse, orient
import calculations.wip.HK.claude.ub_leaf as ub_leaf

GROW_ROOT_BIN = "./grow_root.exe" if os.path.exists("./grow_root.exe") else "./claude/grow_root"
SIZES_STR = "3,5,6,7,9,10,11,12,13"
NODE_CAP = "50000000"
MAXL = "2"

def leaf_to_r4_spec(lf, e0, spec_path, expand_sizes=(7, 9, 10), INF=1000):
    """
    Converts an R=3 leaf (from score_leaf.parse) into a grow_root spec file for R=4,
    allowing ONLY boundary runs bordering a face of size in `expand_sizes` (7, 9, 10)
    to expand to depth 4! All other boundary edges get dep=INF so grow_root skips them.
    """
    oriented_cycles = orient(lf['faces'])
    faces_meta = [(s, d, cyc) for (s, d, _), cyc in zip(lf['faces'], oriented_cycles)]

    # Collect all vertices and edges
    edges_set = set()
    edge_inside_face = {}
    nv = 0
    for fi, (s, d, cyc) in enumerate(faces_meta):
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            nv = max(nv, a + 1, b + 1)
            e = (min(a, b), max(a, b))
            edges_set.add(e)
            edge_inside_face[e] = fi

    edges = sorted(edges_set)
    B_raw = lf['B']  # list of (vertex, flag, dep)
    nb = len(B_raw)
    B_verts = [t[0] for t in B_raw]
    B_fl = [t[1] for t in B_raw]
    B_dep = []

    for i in range(nb):
        a = B_verts[i]
        b = B_verts[(i + 1) % nb]
        fl = B_fl[i]
        orig_d = B_raw[i][2]
        e = (min(a, b), max(a, b))
        fi = edge_inside_face.get(e, None)
        if fl != 0 or fi is None:
            B_dep.append(INF)
        else:
            f_size, f_depth, _ = faces_meta[fi]
            # Only allow 7-, 9-, and 10-faces to expand one more layer (to depth <= 4)
            if f_size in expand_sizes and orig_d <= 3:
                B_dep.append(orig_d)
            else:
                B_dep.append(INF)

    R_new = 4
    with open(spec_path, "w") as f:
        f.write(f"{nv} {len(edges)} {R_new}\n")
        for a, b in edges:
            f.write(f"{a} {b}\n")
        f.write(f"{nb}\n")
        f.write(" ".join(map(str, B_verts)) + "\n")
        f.write(" ".join(map(str, B_dep)) + "\n")
        f.write(" ".join(map(str, B_fl)) + "\n")
        f.write(f"{e0[0]} {e0[1]}\n")
        f.write(f"{len(faces_meta)}\n")
        for s, d, cyc in faces_meta:
            f.write(f"{s} {d} " + " ".join(map(str, cyc)) + "\n")

def count_initial_l2(lf):
    return len({v[1] for v in lf['B'] if v[1] >= 10})

def main():
    os.makedirs("specs_r3", exist_ok=True)
    os.makedirs("leaves_r3", exist_ok=True)
    os.makedirs("specs_r4", exist_ok=True)
    os.makedirs("leaves_r4", exist_ok=True)

    cl = mkpatch.cluster((5, 3, 9, 3, 5))
    cand_edges = mkpatch.all_e0(cl)

    print("=" * 72)
    print(f"STAGE 1: R=3 Enumeration & Scoring for Cluster (5,3,9,3,5) ({len(cand_edges)} edges)")
    print("=" * 72)
    print(f"{'e0 edge':<12} {'leaves':>8} {'worst sum':>12} {'>=8':>6} {'below 8?':>10}")
    print("-" * 72)

    open_edges_leaves = {}

    for e0 in cand_edges:
        tag = f"{e0[0]}_{e0[1]}"
        spec_file = f"specs_r3/spec_{tag}.txt"
        dump_file = f"leaves_r3/leaves_{tag}.txt"

        # 1. Generate R=3 spec using mkpatch.write_spec
        mkpatch.write_spec(cl, e0, spec_file, R=3)

        # 2. Run grow_root
        cmd = [GROW_ROOT_BIN, spec_file, NODE_CAP, SIZES_STR, MAXL, dump_file, "50000"]
        subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)

        # 3. Parse and score leaves with ub_leaf.py
        leaves = parse(dump_file) if os.path.exists(dump_file) else []
        if not leaves:
            print(f"{str(e0):<12} {0:>8} {'none':>12} {0:>6} {'yes':>10}")
            continue

        scored = [(ub_leaf.analyse(lf)[0], lf) for lf in leaves]
        worst = max(s for s, _ in scored)
        ge8 = [(s, lf) for s, lf in scored if s >= 8]
        ok_str = "yes" if worst < 8 else f"NO ({len(ge8)} >= 8)"
        print(f"{str(e0):<12} {len(leaves):>8} {float(worst):>12.2f} {len(ge8):>6} {ok_str:>10}")

        if ge8:
            open_edges_leaves[e0] = ge8

    if not open_edges_leaves:
        print("\nAll edges closed at R=3!")
        return

    print("\n" + "=" * 72)
    print("STAGE 2: Selective R=4 Expansion Around (7, 9, 10)-Faces for Leaves >= 8")
    print("=" * 72)

    for e0, ge8_list in open_edges_leaves.items():
        tag = f"{e0[0]}_{e0[1]}"
        print(f"\n>>> Edge {e0}: Expanding {len(ge8_list)} leaves with R=3 score >= 8 <<<")
        edge_worst_r4 = None
        total_r4_leaves = 0
        total_r4_ge8 = 0

        for idx, (r3_score, lf) in enumerate(ge8_list):
            r4_spec = f"specs_r4/spec_{tag}_leaf{idx}.txt"
            r4_dump = f"leaves_r4/leaves_{tag}_leaf{idx}.txt"

            leaf_to_r4_spec(lf, e0, r4_spec, expand_sizes=(7, 9, 10))
            used_l2 = count_initial_l2(lf)
            rem_l2 = max(0, int(MAXL) - used_l2)

            cmd = [GROW_ROOT_BIN, r4_spec, NODE_CAP, SIZES_STR, str(rem_l2), r4_dump, "50000"]
            subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)

            r4_leaves = parse(r4_dump) if os.path.exists(r4_dump) else []
            total_r4_leaves += len(r4_leaves)

            if not r4_leaves:
                print(f"  Leaf {idx} (R=3: {float(r3_score):.2f}) -> 0 R=4 children (CLOSED / UNSAT)")
                continue

            r4_scores = [ub_leaf.analyse(child)[0] for child in r4_leaves]
            w_r4 = max(r4_scores)
            c_ge8 = sum(1 for s in r4_scores if s >= 8)
            total_r4_ge8 += c_ge8
            if edge_worst_r4 is None or w_r4 > edge_worst_r4:
                edge_worst_r4 = w_r4

            print(f"  Leaf {idx} (R=3: {float(r3_score):.2f}) -> {len(r4_leaves)} R=4 children, "
                  f"worst = {float(w_r4):.2f}, >=8: {c_ge8}")

        status = "CLOSED (< 8)" if (edge_worst_r4 is None or edge_worst_r4 < 8) else f"STILL OPEN ({total_r4_ge8} leaves >= 8)"
        worst_str = "none" if edge_worst_r4 is None else f"{float(edge_worst_r4):.2f}"
        print(f"=== Edge {e0} R=4 Summary: total children={total_r4_leaves}, worst={worst_str} -> {status} ===")

if __name__ == "__main__":
    main()
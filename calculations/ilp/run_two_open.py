#!/usr/bin/env python3
"""
run_two_open.py - Run R=3 grow_root enumeration + leaf scoring for the two
remaining open exempt edges from ilps_e2c.py --pseudo:
  1. (5,3,9,3,5^3) at e0 = (4, 5)   [k = 17, 18]
  2. (6,3,6)       at e0 = (3, 4)   [k = 14]

Usage:
    python run_two_open.py
    python run_two_open.py --maxl 2 --cap 50000000
"""
import argparse
import os
import subprocess
import sys
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTED = os.path.abspath(os.path.join(HERE, "..", "rooted"))
sys.path.insert(0, HERE)
sys.path.insert(0, ROOTED)

from score_leaf import parse

try:
    import ub_leaf_tight as scorer
except ImportError:
    import ub_leaf as scorer

SCORE_FN = getattr(scorer, "analyse_tight", None) or getattr(scorer, "analyse")

# Verified §8.3 patches (consistently oriented face cycles)
CASES = [
    (
        "53935e_4_5",
        "(5,3,9,3,5^3)",
        (4, 5),
        (0, 2, 3, 8, 10, 12),
        [
            (2, 3, 4),
            (8, 10, 9),
            (11, 13, 14),
            (0, 2, 4, 5, 1),
            (10, 12, 13, 11, 9),
            (3, 8, 9, 11, 14, 7, 6, 5, 4),
        ],
    ),
    (
        "636_3_4",
        "(6,3,6)",
        (3, 4),
        (0, 3, 6, 8),
        [
            (3, 6, 4),
            (0, 3, 4, 5, 2, 1),
            (6, 8, 9, 7, 5, 4),
        ],
    ),
]


def find_grow_root():
    for c in (
        os.path.join(ROOTED, "grow_root.exe"), os.path.join(ROOTED, "grow_root"),
        "grow_root.exe", "grow_root",
        "./grow_root.exe", "./grow_root",
        "../grow_root.exe", "../grow_root",
    ):
        if os.path.exists(c):
            return c
    raise FileNotFoundError("grow_root(.exe) not found; compile with: g++ -O3 grow_root.cpp -o grow_root.exe")


def write_patch_spec(P, faces, e0, spec_path, R=3):
    e0_key = (min(e0), max(e0))
    edge_faces = {}
    dir_edges = {}
    nv = 0
    for fi, cyc in enumerate(faces):
        for a, b in zip(cyc, cyc[1:] + cyc[:1]):
            nv = max(nv, a + 1, b + 1)
            k = (min(a, b), max(a, b))
            edge_faces.setdefault(k, []).append(fi)
            dir_edges[(a, b)] = fi

    # Dual BFS depths from faces incident to e0
    adj = [set() for _ in range(len(faces))]
    for fs in edge_faces.values():
        if len(fs) == 2:
            adj[fs[0]].add(fs[1])
            adj[fs[1]].add(fs[0])
    depths = [-1] * len(faces)
    q = deque()
    for fi in edge_faces[e0_key]:
        depths[fi] = 0
        q.append(fi)
    while q:
        u = q.popleft()
        for v in adj[u]:
            if depths[v] == -1:
                depths[v] = depths[u] + 1
                q.append(v)

    # Directed outer boundary cycle (edges appearing only once)
    nxt = {}
    for (a, b), fi in dir_edges.items():
        if (b, a) not in dir_edges:
            nxt[a] = (b, fi)
    B_verts, B_dep, B_fl = [], [], []
    p_edges = {(P[i], P[i + 1]) for i in range(len(P) - 1)}
    cur = P[0]
    for _ in range(len(nxt)):
        b, fi = nxt[cur]
        B_verts.append(cur)
        if (cur, b) in p_edges:
            B_fl.append(1)
            B_dep.append(1000)
        else:
            B_fl.append(0)
            B_dep.append(depths[fi])
        cur = b
    assert cur == P[0], "Boundary did not close cleanly"

    edges = sorted(edge_faces.keys())
    with open(spec_path, "w") as f:
        f.write(f"{nv} {len(edges)} {R}\n")
        for a, b in edges:
            f.write(f"{a} {b}\n")
        f.write(f"{len(B_verts)}\n")
        f.write(" ".join(map(str, B_verts)) + "\n")
        f.write(" ".join(map(str, B_dep)) + "\n")
        f.write(" ".join(map(str, B_fl)) + "\n")
        f.write(f"{e0[0]} {e0[1]}\n")
        f.write(f"{len(faces)}\n")
        for fi, cyc in enumerate(faces):
            f.write(f"{len(cyc)} {depths[fi]} " + " ".join(map(str, cyc)) + "\n")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--r", type=int, default=3)
    ap.add_argument("--maxl", type=int, default=2)
    ap.add_argument("--cap", type=int, default=50_000_000)
    ap.add_argument("--maxdump", type=int, default=50_000)
    ap.add_argument("--sizes", default="3,5,6,7,9,10,11,12,13")
    ap.add_argument("--outdir", default="open_two")
    args = ap.parse_args()

    bin_path = find_grow_root()
    os.makedirs(args.outdir, exist_ok=True)
    print(f"Using binary: {bin_path} | scorer: {scorer.__name__}.{SCORE_FN.__name__}")
    print(f"{'case':<16} {'e0':<8} {'leaves':>8} {'worst':>8} {'>=8':>6}  grow_root summary")
    print("-" * 80)

    for tag, label, e0, P, faces in CASES:
        spec = os.path.join(args.outdir, f"{tag}.spec")
        dump = os.path.join(args.outdir, f"{tag}.leaves")
        write_patch_spec(P, faces, e0, spec, R=args.r)

        cmd = [bin_path, spec, str(args.cap), args.sizes, str(args.maxl), dump, str(args.maxdump)]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
        summary = " | ".join(line.strip() for line in proc.stdout.splitlines() if line.strip())

        leaves = parse(dump) if os.path.exists(dump) else []
        if not leaves:
            print(f"{label:<16} {str(e0):<8} {0:>8} {'none':>8} {0:>6}  {summary}")
            continue

        scores = [SCORE_FN(lf)[0] for lf in leaves]
        worst = max(scores)
        ge8 = sum(1 for s in scores if s >= 8)
        print(f"{label:<16} {str(e0):<8} {len(leaves):>8} {float(worst):>8.2f} {ge8:>6}  {summary}")


if __name__ == "__main__":
    main()
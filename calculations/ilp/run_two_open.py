#!/usr/bin/env python3
"""
run_two_open.py - Run R=3 grow_root enumeration + leaf scoring for the two
remaining open exempt edges from ilps_e2c.py --pseudo:
  1. (5,3,9,3,5^3) at e0 = (4, 5)   [k = 17, 18]
  2. (6,3,6)       at e0 = (3, 4)   [k = 14]

Uses grow_root_fast (when compiled) + multi-core dynamic prefix splitting + ub_leaf_dp
and streams live progress & ETA to Discord when DISCORD_WEBHOOK is configured.

Usage:
    python run_two_open.py
    python run_two_open.py --maxl 2 --jobs 12 --split 2
    python run_two_open.py --only 53935e_4_5 --maxl 4
"""
import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys
import tempfile
import time
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
ROOTED = os.path.abspath(os.path.join(HERE, "..", "rooted"))
TOOLS = os.path.abspath(os.path.join(HERE, "..", "..", "tools"))
sys.path.insert(0, HERE)
sys.path.insert(0, ROOTED)
sys.path.insert(0, TOOLS)

from discord_progress import DiscordProgress
from score_leaf import parse

try:
    import ub_leaf_dp as scorer
except ImportError:
    try:
        import ub_leaf_tight as scorer
    except ImportError:
        import ub_leaf as scorer

SCORE_FN = getattr(scorer, "analyse", None) or getattr(scorer, "analyse_tight")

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
        os.path.join(ROOTED, "grow_root_fast.exe"), os.path.join(ROOTED, "grow_root_fast"),
        os.path.join(ROOTED, "grow_root.exe"), os.path.join(ROOTED, "grow_root"),
        "grow_root_fast.exe", "grow_root_fast",
        "grow_root.exe", "grow_root",
        "../grow_root.exe", "../grow_root",
    ):
        if os.path.exists(c):
            return os.path.abspath(c)
    raise FileNotFoundError(
        "grow_root binary not found; compile with: "
        "g++ -O3 -march=native -std=c++17 -Icalculations/r3_closure -o calculations/rooted/grow_root_fast.exe calculations/r3_closure/grow_root_fast.cpp"
    )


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


def _split_prefix(bin_path, spec, pfx, depth, sizes, maxl, maxdump, tmp_dir):
    safe = pfx.replace(".", "_") or "root"
    sf = os.path.join(tmp_dir, f"sp_{safe}_{depth}.txt")
    lf = os.path.join(tmp_dir, f"sp_{safe}_{depth}.leaves")
    env = dict(os.environ, GR_SPLIT=str(depth), GR_SPLITFILE=sf)
    if pfx:
        env["GR_PREFIX"] = pfx
    r = subprocess.run(
        [bin_path, spec, "10000000", sizes, str(maxl), lf, str(maxdump)],
        capture_output=True, text=True, env=env, timeout=120, check=True,
    )
    kids = [l.strip() for l in open(sf).read().splitlines() if l.strip()] if os.path.exists(sf) else []
    m = re.search(r"nodes=(\d+).*complete_leaves=(\d+)", r.stdout)
    nodes = int(m.group(1)) if m else 0
    nleaves = int(m.group(2)) if m else 0
    leaf_txt = open(lf).read() if os.path.exists(lf) else ""
    for fpath in (sf, lf):
        try:
            os.remove(fpath)
        except OSError:
            pass
    return kids, nodes, nleaves, leaf_txt


def _run_chunk(args):
    bin_path, spec, pfx, cap, sizes, maxl, maxdump, tmo, tmp_dir = args
    safe = pfx.replace(".", "_") or "root"
    lf = os.path.join(tmp_dir, f"ch_{safe}.leaves")
    env = dict(os.environ)
    if pfx:
        env["GR_PREFIX"] = pfx
    try:
        r = subprocess.run(
            [bin_path, spec, str(cap), sizes, str(maxl), lf, str(maxdump)],
            capture_output=True, text=True, env=env, timeout=tmo,
        )
    except subprocess.TimeoutExpired:
        try:
            os.remove(lf)
        except OSError:
            pass
        return pfx, "TIMEOUT", 0, 0, ""
    out = r.stdout.strip()
    if r.returncode != 0 or "CAP HIT" in out:
        try:
            os.remove(lf)
        except OSError:
            pass
        return pfx, "CAP", 0, 0, ""
    m = re.search(r"nodes=(\d+) complete_leaves=(\d+)", out)
    nodes = int(m.group(1)) if m else 0
    nleaves = int(m.group(2)) if m else 0
    leaf_txt = open(lf).read() if os.path.exists(lf) else ""
    try:
        os.remove(lf)
    except OSError:
        pass
    return pfx, "OK", nodes, nleaves, leaf_txt


def enumerate_parallel(bin_path, spec, dump_path, args, dp, label):
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="ep64_open2_") as tmp_dir:
        if args.split <= 0 or args.jobs <= 1:
            cmd = [bin_path, spec, str(args.cap), args.sizes, str(args.maxl), dump_path, str(args.maxdump)]
            proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
            summary = " | ".join(line.strip() for line in proc.stdout.splitlines() if line.strip())
            return summary

        kids, tot_nodes, tot_leaves, root_txt = _split_prefix(
            bin_path, spec, "", args.split, args.sizes, args.maxl, args.maxdump, tmp_dir
        )
        leaf_chunks = [root_txt] if root_txt else []
        queue = deque(kids)
        done_chunks = 0
        resplits = 0
        total_chunks = len(kids)
        dp.update(done=0, total=max(1, total_chunks), detail=f"{label}: split={args.split} ({len(kids)} chunks)", force=True)

        with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:
            inflight = {}
            while queue or inflight:
                while queue and len(inflight) < args.jobs * 2:
                    pfx = queue.popleft()
                    fut = ex.submit(
                        _run_chunk,
                        (bin_path, spec, pfx, args.chunk_cap, args.sizes, args.maxl, args.maxdump, args.tmo, tmp_dir),
                    )
                    inflight[fut] = pfx
                done_set, _ = cf.wait(list(inflight.keys()), timeout=2.0, return_when=cf.FIRST_COMPLETED)
                for fut in done_set:
                    pfx = inflight.pop(fut)
                    _, st, nd, lv, ltxt = fut.result()
                    if st == "OK":
                        tot_nodes += nd
                        tot_leaves += lv
                        if ltxt:
                            leaf_chunks.append(ltxt)
                        done_chunks += 1
                    else:
                        d_cur = len(pfx.split(".")) if pfx else 0
                        sub, snd, slv, stxt = _split_prefix(
                            bin_path, spec, pfx, d_cur + args.resplit_step, args.sizes, args.maxl, args.maxdump, tmp_dir
                        )
                        tot_nodes += snd
                        tot_leaves += slv
                        if stxt:
                            leaf_chunks.append(stxt)
                        for c in reversed(sub):
                            queue.appendleft(c)
                        resplits += 1
                        total_chunks = done_chunks + len(inflight) + len(queue)
                dp.update(
                    done=done_chunks,
                    total=max(1, total_chunks),
                    detail=f"{label}: chunks={done_chunks}/{total_chunks} (resplits={resplits}) | nodes={tot_nodes:,} leaves={tot_leaves}",
                )

        with open(dump_path, "w") as fo:
            for txt in leaf_chunks:
                fo.write(txt)
        dt = time.time() - t0
        return f"nodes={tot_nodes} complete_leaves={tot_leaves} time={dt:.2f}s (chunks={done_chunks}, resplits={resplits})"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--r", type=int, default=3)
    ap.add_argument("--maxl", type=int, default=2)
    ap.add_argument("--cap", type=int, default=50_000_000)
    ap.add_argument("--chunk-cap", type=int, default=2_000_000)
    ap.add_argument("--maxdump", type=int, default=50_000)
    ap.add_argument("--sizes", default="3,5,6,7,9,10,11,12,13")
    ap.add_argument("--outdir", default=os.path.join(HERE, "open_two"))
    ap.add_argument("--jobs", type=int, default=min(12, os.cpu_count() or 4))
    ap.add_argument("--split", type=int, default=2, help="initial GR_SPLIT depth (0 = single-threaded)")
    ap.add_argument("--resplit-step", type=int, default=2)
    ap.add_argument("--tmo", type=int, default=30, help="per-chunk timeout seconds before resplitting")
    ap.add_argument("--only", default="", help="comma-separated tags to run (e.g. 53935e_4_5)")
    args = ap.parse_args()

    selected = [c for c in CASES if not args.only or c[0] in set(args.only.split(","))]
    bin_path = find_grow_root()
    os.makedirs(args.outdir, exist_ok=True)
    print(f"Using binary: {bin_path} | scorer: {scorer.__name__}.{SCORE_FN.__name__} | jobs={args.jobs} split={args.split}")
    print(f"{'case':<16} {'e0':<8} {'leaves':>8} {'worst':>8} {'>=8':>6}  grow_root summary")
    print("-" * 80)

    results_lines = []
    for tag, label, e0, P, faces in selected:
        spec = os.path.join(args.outdir, f"{tag}.spec")
        dump = os.path.join(args.outdir, f"{tag}.leaves")
        write_patch_spec(P, faces, e0, spec, R=args.r)

        with DiscordProgress(f"run_two_open: {tag} (R={args.r}, L={args.maxl})", unit="chunks") as dp:
            summary = enumerate_parallel(bin_path, spec, dump, args, dp, f"{label}@{e0}")
            leaves = parse(dump) if os.path.exists(dump) else []
            if not leaves:
                line = f"{label:<16} {str(e0):<8} {0:>8} {'none':>8} {0:>6}  {summary}"
                print(line, flush=True)
                results_lines.append(line)
                dp.finish(f"{label}@{e0}: 0 leaves | {summary}", ok=True)
                continue

            scores = [SCORE_FN(lf)[0] for lf in leaves]
            worst = max(scores)
            ge8 = sum(1 for s in scores if s >= 8)
            line = f"{label:<16} {str(e0):<8} {len(leaves):>8} {float(worst):>8.2f} {ge8:>6}  {summary}"
            print(line, flush=True)
            results_lines.append(line)
            dp.finish(f"{label}@{e0}: {len(leaves)} leaves, worst={float(worst):.2f} (>=8: {ge8}) | {summary}", ok=(ge8 == 0))


if __name__ == "__main__":
    main()

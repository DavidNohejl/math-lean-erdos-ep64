"""
Draws figure 3 of Heckman-Krakovski (2013)
"""

plt = None  # matplotlib is imported lazily in draw_all(), so the table modes run without a display

def build_fig3_patch(name):
    edges, base_edges, vertices, labels = [], [], set(), []

    def add_edge(p1, p2, is_base=False):
        p1, p2 = (round(float(p1[0]), 3), round(float(p1[1]), 3)), (round(float(p2[0]), 3), round(float(p2[1]), 3))
        if p1 != p2:
            if (p1, p2) not in edges and (p2, p1) not in edges:
                edges.append((p1, p2))
            vertices.update([p1, p2])
            if is_base and (p1, p2) not in base_edges and (p2, p1) not in base_edges:
                base_edges.append((p1, p2))

    def add_chain(pts, is_base=False):
        for k in range(len(pts) - 1):
            add_edge(pts[k], pts[k + 1], is_base=is_base)

    # Helper: Core (6, 3, 6) with inverted 3 and top cap (cap_type = 6 or 9)
    def add_core_636_cap(cap_type=6):
        add_chain([(0, 0), (1.0, 0), (2.0, 0)], is_base=True)
        add_chain([(0, 0), (0, 0.5), (0.35, 1.0), (0.7, 1.0), (1.0, 0.5), (1.0, 0)])
        add_chain([(2.0, 0), (2.0, 0.5), (1.65, 1.0), (1.3, 1.0), (1.0, 0.5)])
        add_edge((0.7, 1.0), (1.3, 1.0))
        # Cap on top from x=0.35 to x=1.65, y=1.0 to y=1.45
        add_edge((0.35, 1.0), (0.35, 1.45))
        add_edge((1.65, 1.0), (1.65, 1.45))
        if cap_type == 6:
            add_edge((0.35, 1.45), (1.65, 1.45))
            labels.append((1.0, 1.22, "6"))
        else:
            top_pts = [(0.35 + k * (1.3 / 4.0), 1.45) for k in range(5)]
            add_chain(top_pts)
            labels.append((1.0, 1.22, "9"))
        labels.extend([(0.5, 0.25, "6"), (1.5, 0.25, "6"), (1.0, 0.82, "3")])

    # Helper: Right-side (9; 3; 5^3) assembly starting at x0
    def add_9_3_5sup3(x0):
        # 9-face: base (x0, 0) to (x0+1.0, 0), left wall has 2 mid vertices + top
        add_chain([(x0, 0), (x0 + 1.0, 0), (x0 + 2.0, 0), (x0 + 2.6, 0)], is_base=True)
        add_chain([(x0, 0), (x0, 0.45), (x0, 0.9), (x0, 1.35), (x0 + 0.5, 1.35), (x0 + 2.6, 1.0)])
        # Interior 3: (x0+1.0, 0), (x0+2.0, 0), (x0+1.5, 0.65)
        add_edge((x0 + 1.0, 0), (x0 + 1.5, 0.65))
        add_edge((x0 + 2.0, 0), (x0 + 1.5, 0.65))
        # 5-face & 3-ear on right
        add_edge((x0 + 1.5, 0.65), (x0 + 2.05, 0.88))
        add_edge((x0 + 2.05, 0.88), (x0 + 2.6, 0.7))
        add_edge((x0 + 2.05, 0.88), (x0 + 2.6, 1.0))
        add_chain([(x0 + 2.6, 0), (x0 + 2.6, 0.7), (x0 + 2.6, 1.0)])
        labels.extend([(x0 + 0.55, 0.22, "9"), (x0 + 1.5, 0.22, "3"), (x0 + 2.25, 0.22, "5"), (x0 + 2.42, 0.85, "3")])

    # --- ROW 1: J_C^3 ---
    if name == "(3; 5^3)":
        add_chain([(0, 0), (1.0, 0), (1.6, 0)], is_base=True)
        add_edge((0, 0), (0.5, 0.7))
        add_edge((1.0, 0), (0.5, 0.7))
        add_edge((0.5, 0.7), (1.05, 0.95))
        add_edge((1.05, 0.95), (1.6, 0.75))
        add_edge((1.05, 0.95), (1.6, 1.05))
        add_chain([(1.6, 0), (1.6, 0.75), (1.6, 1.05)])
        labels.extend([(0.5, 0.2, "3"), (1.25, 0.2, "5"), (1.42, 0.9, "3")])

    # --- ROW 2: J_C^5 ---
    elif name == "(66; 65; 66)":
        add_chain([(0, 0), (1.0, 0), (2.0, 0)], is_base=True)
        add_chain([(0, 0), (0, 0.5), (0, 1.0), (0, 1.5), (0, 2.0)])
        add_chain([(2.0, 0), (2.0, 0.5), (2.0, 1.0), (2.0, 1.5), (2.0, 2.0)])
        add_edge((1.0, 0), (1.0, 0.45))
        add_chain([(1.0, 0.45), (0.75, 1.0), (0.75, 1.5), (0.75, 2.0)])
        add_chain([(1.0, 0.45), (1.25, 1.0), (1.25, 1.5), (1.25, 2.0)])
        add_edge((0, 1.0), (0.75, 1.0))
        add_edge((1.25, 1.0), (2.0, 1.0))
        add_edge((0.75, 1.5), (1.25, 1.5))
        add_chain([(0, 2.0), (0.75, 2.0), (0.91, 2.0), (1.08, 2.0), (1.25, 2.0), (2.0, 2.0)])
        labels.extend([(0.5, 0.25, "6"), (1.5, 0.25, "6"), (1.0, 0.95, "5"), (0.38, 1.35, "6"), (1.62, 1.35, "6"), (1.0, 1.72, "6")])

    elif name == "(66566)":
        add_chain([(0, 0), (0.5, 0), (1.0, 0), (1.5, 0)], is_base=True)
        add_chain([(0, 0), (0, 0.28), (0, 0.55), (0.25, 0.55), (0.5, 0.55), (0.5, 0)])
        add_chain([(1.5, 0), (1.5, 0.28), (1.5, 0.55), (1.25, 0.55), (1.0, 0.55), (1.0, 0)])
        add_chain([(0.5, 0.55), (0.75, 1.0), (1.0, 0.55)])
        add_chain([(0.25, 0.55), (0.25, 1.45), (0.5, 1.45), (0.75, 1.45), (1.0, 1.45), (1.25, 1.45), (1.25, 0.55)])
        add_edge((0.75, 1.0), (0.75, 1.45))
        labels.extend([(0.25, 0.22, "6"), (0.75, 0.22, "5"), (1.25, 0.22, "6"), (0.48, 0.85, "6"), (1.02, 0.85, "6")])

    # --- ROW 3: J_C^6 ---
    elif name == "(6; 6/3; 6)":
        add_core_636_cap(6)

    elif name == "(6; 6/3; 6; 5)":
        add_core_636_cap(6)
        add_edge((2.0, 0), (2.5, 0), is_base=True)
        add_chain([(2.0, 0.5), (2.5, 0.5), (2.5, 0.25), (2.5, 0)])
        labels.append((2.25, 0.2, "5"))

    elif name == "(6; 6/3; 6; 5; 3)":
        add_core_636_cap(6)
        add_chain([(2.0, 0), (2.5, 0), (3.0, 0)], is_base=True)
        add_chain([(2.0, 0.5), (2.5, 0.75), (2.5, 0.5), (2.5, 0)])
        add_edge((2.5, 0.5), (3.0, 0))
        labels.extend([(2.25, 0.25, "5"), (2.68, 0.2, "3")])

    elif name == "(6; 6/3; 6; 6; 3)":
        add_core_636_cap(6)
        add_chain([(2.0, 0), (2.8, 0), (3.3, 0)], is_base=True)
        add_chain([(2.0, 0.5), (2.35, 1.0), (2.8, 1.0), (2.8, 0.5), (2.8, 0)])
        add_edge((2.8, 0.5), (3.3, 0))
        labels.extend([(2.45, 0.25, "6"), (2.98, 0.2, "3")])

    # --- ROW 4: J_C^{6*} ---
    elif name == "(6; 9/3; 6)":
        add_core_636_cap(9)

    # --- ROW 5-7: J_C^9 ---
    elif name == "(9; 3; 5^3)":
        add_9_3_5sup3(0.0)

    elif name == "(3; 9; 3; 5^3)":
        add_edge((0, 0), (0.5, 0), is_base=True)
        add_edge((0, 0), (0.5, 0.45))
        labels.append((0.35, 0.18, "3"))
        add_9_3_5sup3(0.5)

    elif name == "(5; 9; 3; 5^3)":
        add_edge((0, 0), (0.5, 0), is_base=True)
        add_chain([(0, 0), (0, 0.45), (0.25, 0.9), (0.5, 0.45)])
        labels.append((0.25, 0.22, "5"))
        add_9_3_5sup3(0.5)

    elif name == "(5; 3; 9; 3; 5^3)":
        add_chain([(0, 0), (0.5, 0), (1.0, 0)], is_base=True)
        add_chain([(0, 0), (0, 0.9), (1.0, 0.9)])
        add_edge((0.5, 0), (1.0, 0.45))
        labels.extend([(0.3, 0.22, "5"), (0.82, 0.18, "3")])
        add_9_3_5sup3(1.0)

    elif name == "(5^3; 3; 9; 3; 5^3)":
        add_chain([(0, 0), (0.5, 0), (1.0, 0)], is_base=True)
        add_chain([(0, 0), (0, 0.9), (1.0, 0.9)])
        add_edge((0, 0.9), (1.0, 1.35))
        add_edge((0.5, 0), (1.0, 0.45))
        labels.extend([(0.3, 0.22, "5"), (0.82, 0.18, "3"), (0.68, 1.05, "3")])
        add_9_3_5sup3(1.0)

    elif name == "(9; 5^3; 3)":
        add_chain([(0, 0), (1.0, 0), (2.0, 0), (2.5, 0)], is_base=True)
        add_chain([(0, 0), (0, 0.5), (0, 1.0), (0.25, 1.0), (0.5, 1.0), (0.75, 1.0), (1.0, 1.0), (1.0, 0.5), (1.0, 0)])
        add_chain([(1.0, 1.0), (1.5, 1.0), (1.0, 0.5)])
        add_chain([(1.5, 1.0), (2.0, 0.5), (2.0, 0)])
        add_edge((2.0, 0.5), (2.5, 0))
        labels.extend([(0.5, 0.22, "9"), (1.18, 0.82, "3"), (1.5, 0.22, "5"), (2.18, 0.18, "3")])

    elif name == "(3; 9; 5^3; 3)":
        add_edge((0, 0), (0.5, 0), is_base=True)
        add_edge((0, 0), (0.5, 0.5))
        labels.append((0.35, 0.18, "3"))
        e_sub, b_sub, _, l_sub = build_fig3_patch("(9; 5^3; 3)")
        for p1, p2 in e_sub:
            add_edge((p1[0] + 0.5, p1[1]), (p2[0] + 0.5, p2[1]), is_base=((p1, p2) in b_sub))
        for lx, ly, txt in l_sub:
            labels.append((lx + 0.5, ly, txt))

    elif name == "(5^3; 3; 9; 5; 9; 3; 5^3)":
        # Left (5^3; 3; 9) + middle 5 + right (9; 3; 5^3)
        add_chain([(0, 0), (0.7, 0), (1.4, 0), (2.5, 0), (3.5, 0)], is_base=True)
        add_chain([(0, 0), (0, 0.7), (0, 1.15), (0.55, 0.9), (0, 0.7)])
        add_edge((0.55, 0.9), (1.0, 0.65))
        add_edge((0.7, 0), (1.0, 0.65))
        add_edge((1.4, 0), (1.0, 0.65))
        add_edge((0, 1.15), (2.0, 1.35))
        add_chain([(2.0, 1.35), (2.5, 1.35), (2.5, 0.9), (2.5, 0.45), (2.5, 0)])
        # Middle peaked 5
        add_chain([(2.5, 0.45), (3.0, 0.9), (3.5, 0.45)])
        labels.extend([(0.18, 0.92, "3"), (0.45, 0.22, "5"), (1.0, 0.22, "3"), (1.9, 0.22, "9"), (3.0, 0.22, "5")])
        # Right (9; 3; 5^3) at x0 = 3.5
        add_9_3_5sup3(3.5)

    return edges, base_edges, vertices, labels


fig3_configs = [
    "(3; 5^3)",
    "(66; 65; 66)", "(66566)",
    "(6; 6/3; 6)", "(6; 6/3; 6; 5)", "(6; 6/3; 6; 5; 3)", "(6; 6/3; 6; 6; 3)",
    "(6; 9/3; 6)",
    "(9; 3; 5^3)", "(3; 9; 3; 5^3)", "(5; 9; 3; 5^3)",
    "(5; 3; 9; 3; 5^3)", "(5^3; 3; 9; 3; 5^3)", "(9; 5^3; 3)",
    "(3; 9; 5^3; 3)", "(5^3; 3; 9; 5; 9; 3; 5^3)"
]


# ======================================================================
# EXTENSION (added): planar-face extraction, validity checks, omega and
# the transcript / markdown / csv / json / face-list tables.
#
# Everything above this line is the original drawing code, unchanged,
# except line 5 (matplotlib import made lazy).
#
# Usage:
#   python3 fig3_table.py                         # transcript lines (default)
#   python3 fig3_table.py --format md --omega     # markdown table with Omega
#   python3 fig3_table.py --format csv --omega
#   python3 fig3_table.py --format faces          # face-cycle lists, one block per type
#   python3 fig3_table.py --format json --omega -o fig3.json
#   python3 fig3_table.py --plot                  # draw the figure (needs a display)
#   python3 fig3_table.py --only "(9; 3; 5^3)"    # restrict to one type
# ======================================================================
import argparse
import itertools
import json
import math
import sys
from collections import Counter, defaultdict


def draw_all(show=True, save=None):
    import matplotlib.pyplot as _plt
    fig, axes = _plt.subplots(4, 4, figsize=(16, 12))
    for ax, name in zip(axes.flat, fig3_configs):
        edges, base_edges, vertices, labels = build_fig3_patch(name)
        for p1, p2 in edges:
            ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color='black', lw=1.1)
        for p1, p2 in base_edges:
            ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color='black', lw=3.0)
        vx, vy = zip(*vertices)
        ax.scatter(vx, vy, color='black', s=18, zorder=5)
        for lx, ly, txt in labels:
            ax.text(lx, ly, txt, fontsize=9, ha='center', va='center', fontfamily='serif')
        ax.set_title(name, fontsize=8, pad=4)
        ax.set_aspect('equal')
        ax.axis('off')
    _plt.tight_layout()
    if save:
        fig.savefig(save, dpi=150)
    if show:
        _plt.show()


# ---- planar structure ------------------------------------------------
def planar_faces(edges):
    """Faces of the straight-line plane graph. Returns (inner faces, outer face), each a list of points."""
    nb = defaultdict(list)
    for a, b in edges:
        nb[a].append(b)
        nb[b].append(a)
    for v in nb:
        nb[v].sort(key=lambda w: math.atan2(w[1] - v[1], w[0] - v[0]))
    seen, faces = set(), []
    for a, b in edges:
        for u, v in ((a, b), (b, a)):
            if (u, v) in seen:
                continue
            cyc, x, y = [], u, v
            while (x, y) not in seen:
                seen.add((x, y))
                cyc.append(x)
                ring = nb[y]
                x, y = y, ring[(ring.index(x) - 1) % len(ring)]
            faces.append(cyc)

    def area(c):
        return 0.5 * sum(c[i][0] * c[(i + 1) % len(c)][1] - c[(i + 1) % len(c)][0] * c[i][1]
                         for i in range(len(c)))
    outer = min(faces, key=area)
    return [c for c in faces if c is not outer], outer


def count_crossings(edges):
    """Proper crossings between two edges that share no endpoint."""
    def ccw(a, b, c):
        return (c[1] - a[1]) * (b[0] - a[0]) - (b[1] - a[1]) * (c[0] - a[0])
    bad = 0
    for (a, b), (c, d) in itertools.combinations(edges, 2):
        if len({a, b, c, d}) < 4:
            continue
        if ccw(a, c, d) * ccw(b, c, d) < 0 and ccw(a, b, c) * ccw(a, b, d) < 0:
            bad += 1
    return bad


def count_tjunctions(edges, vertices, eps=1e-9):
    """Vertices lying in the interior of an edge they are not an endpoint of (would silently break face tracing)."""
    bad = 0
    for (a, b) in edges:
        for p in vertices:
            if p in (a, b):
                continue
            cross = (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])
            if abs(cross) > eps:
                continue
            dot = (p[0] - a[0]) * (b[0] - a[0]) + (p[1] - a[1]) * (b[1] - a[1])
            if 0 < dot < (b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2:
                bad += 1
    return bad


def base_path(base_edges):
    """Ordered vertex list of the bold base path P (a simple path)."""
    adj = defaultdict(list)
    for a, b in base_edges:
        adj[a].append(b)
        adj[b].append(a)
    ends = sorted(v for v in adj if len(adj[v]) == 1)
    path, prev, cur = [ends[0]], None, ends[0]
    while True:
        nxt = [w for w in adj[cur] if w != prev]
        if not nxt:
            break
        prev, cur = cur, nxt[0]
        path.append(cur)
    return path


# ---- extension set Omega ---------------------------------------------
def omega_set(P_ids, faces_ids, ext_len=40):
    """Exact {|C| - |f|} over simple cycles C = f xor (subset of the patch faces); f = P + ext_len extra vertices."""
    fc = list(P_ids) + [("ext", j) for j in range(ext_len)]
    f_edges = {frozenset((a, b)) for a, b in zip(fc, fc[1:] + fc[:1])}
    face_edges = [{frozenset((a, b)) for a, b in zip(c, c[1:] + c[:1])} for c in faces_ids]
    out = set()
    for r in range(len(face_edges) + 1):
        for sel in itertools.combinations(range(len(face_edges)), r):
            E = set(f_edges)
            for i in sel:
                E ^= face_edges[i]
            deg = Counter()
            for e in E:
                for v in e:
                    deg[v] += 1
            if any(d != 2 for d in deg.values()):
                continue
            adj = defaultdict(list)
            for e in E:
                a, b = tuple(e)
                adj[a].append(b)
                adj[b].append(a)
            stack = [next(iter(adj))]
            seen = {stack[0]}
            while stack:
                v = stack.pop()
                for w in adj[v]:
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
            if len(seen) == len(adj):
                out.add(len(E) - len(f_edges))
    return sorted(out)


# ---- one record per configuration -------------------------------------
def analyse(name, with_omega=False, omega_max_faces=13):
    edges, base_edges, vertices, labels = build_fig3_patch(name)
    pts = sorted(vertices)                         # vertex ids = rank by (x, y)
    vid = {p: i for i, p in enumerate(pts)}
    inner, outer = planar_faces(edges)
    faces_ids = [[vid[p] for p in c] for c in inner]
    P_pts = base_path(base_edges)
    P_ids = [vid[p] for p in P_pts]
    deg = Counter()
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    edge_face = Counter()
    for c in faces_ids:
        for a, b in zip(c, c[1:] + c[:1]):
            edge_face[frozenset((a, b))] += 1
    sizes = sorted(len(c) for c in inner)
    label_sizes = sorted(int(t) for _, _, t in labels)
    checks = {
        "euler_V-E+F=1": len(pts) - len(edges) + len(inner) == 1,
        "max_degree<=3": max(deg.values()) <= 3,
        "no_crossings": count_crossings(edges) == 0,
        "no_T_junctions": count_tjunctions(edges, vertices) == 0,
        "face_sizes==labels": sizes == label_sizes,
        "P_edges_on_one_inner_face": all(edge_face[frozenset(e)] == 1 for e in zip(P_ids, P_ids[1:])),
    }
    rec = dict(name=name, V=len(pts), E=len(edges), F=len(inner), face_sizes=sizes,
               P_edges=len(P_ids) - 1, P_vertices=len(P_ids), P=P_ids, faces=faces_ids,
               coords={i: p for p, i in vid.items()}, checks=checks, ok=all(checks.values()),
               omega=None)
    if with_omega:
        rec["omega"] = omega_set(P_ids, faces_ids) if len(faces_ids) <= omega_max_faces else None
    return rec


def fmt_set(s):
    """Compact interval notation: [0, 4] \\ {2} style is avoided; use explicit runs."""
    if s is None:
        return "n/a"
    s = list(s)
    runs, start = [], None
    for i, x in enumerate(s):
        if start is None:
            start = prev = x
        elif x == prev + 1:
            prev = x
        else:
            runs.append((start, prev))
            start = prev = x
    if start is not None:
        runs.append((start, prev))
    return "{" + ", ".join(f"{a}" if a == b else f"{a}..{b}" for a, b in runs) + "}"


def print_transcript(recs):
    """Same line format as the 'Reference Table' in the transcript of the paper."""
    for r in recs:
        print(f"- {r['name']}: |V(X)|={r['V']}, |E(X)|={r['E']} | "
              f"P(X) has {r['P_edges']} edges, {r['P_vertices']} vertices.")


def print_md(recs, with_omega):
    head = "| type | \\|V\\| | \\|E\\| | faces | \\|P\\| edges | \\|P\\| vertices |"
    sep = "|---|---|---|---|---|---|"
    if with_omega:
        head += " Omega (geometric) |"
        sep += "---|"
    head += " checks |"
    sep += "---|"
    print(head)
    print(sep)
    for r in recs:
        row = (f"| {r['name']} | {r['V']} | {r['E']} | {','.join(map(str, r['face_sizes']))} "
               f"| {r['P_edges']} | {r['P_vertices']} |")
        if with_omega:
            row += f" {fmt_set(r['omega'])} |"
        row += " ok |" if r["ok"] else " FAIL: " + ",".join(k for k, v in r["checks"].items() if not v) + " |"
        print(row)


def print_csv(recs, with_omega):
    cols = ["type", "V", "E", "F", "face_sizes", "P_edges", "P_vertices"] + (["omega"] if with_omega else []) + ["ok"]
    print(",".join(cols))
    for r in recs:
        vals = [f'"{r["name"]}"', r["V"], r["E"], r["F"], '"' + " ".join(map(str, r["face_sizes"])) + '"',
                r["P_edges"], r["P_vertices"]]
        if with_omega:
            vals.append('"' + " ".join(map(str, r["omega"])) + '"' if r["omega"] is not None else '""')
        vals.append(r["ok"])
        print(",".join(map(str, vals)))


def print_faces(recs):
    """Face-list format: one block per type; vertex ids are ranks by (x, y); P is the base path left to right."""
    for r in recs:
        print(f"type: {r['name']}")
        print(f"V: {r['V']}   E: {r['E']}")
        print("P: " + " ".join(map(str, r["P"])))
        print("faces:")
        for c in sorted(r["faces"], key=lambda c: (len(c), c)):
            print(f"  {len(c)}: " + " ".join(map(str, c)))
        print()


def main():
    ap = argparse.ArgumentParser(description="Tables for Figure 3 of Heckman-Krakovski from the drawing code")
    ap.add_argument("--format", choices=["transcript", "md", "csv", "faces", "json"], default="transcript")
    ap.add_argument("--omega", action="store_true", help="also compute the geometric extension set Omega")
    ap.add_argument("--only", help="restrict to one configuration name, e.g. \"(9; 3; 5^3)\"")
    ap.add_argument("--plot", action="store_true", help="draw the figure instead of printing a table")
    ap.add_argument("--save-plot", help="save the figure to this file (implies --plot, no window)")
    ap.add_argument("-o", "--output", help="write the table to this file instead of stdout")
    args = ap.parse_args()

    if args.plot or args.save_plot:
        draw_all(show=not args.save_plot, save=args.save_plot)
        return

    names = [n for n in fig3_configs if not args.only or n == args.only]
    if not names:
        sys.exit(f"unknown configuration {args.only!r}; choose from: {fig3_configs}")
    recs = [analyse(n, with_omega=args.omega or args.format == "json") for n in names]

    out = open(args.output, "w") if args.output else None
    if out:
        sys.stdout = out
    try:
        if args.format == "transcript":
            print_transcript(recs)
        elif args.format == "md":
            print_md(recs, args.omega)
        elif args.format == "csv":
            print_csv(recs, args.omega)
        elif args.format == "faces":
            print_faces(recs)
        else:
            json.dump([{k: v for k, v in r.items() if k != "coords"} for r in recs], sys.stdout, indent=1)
            print()
    finally:
        if out:
            sys.stdout = sys.__stdout__
            out.close()
    bad = [r["name"] for r in recs if not r["ok"]]
    if bad:
        print("WARNING: validity checks failed for: " + ", ".join(bad), file=sys.stderr)


if __name__ == "__main__":
    main()

"""
Draws figure 3 of Heckman-Krakovski (2013)
"""

import matplotlib.pyplot as plt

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

fig, axes = plt.subplots(4, 4, figsize=(16, 12))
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

plt.tight_layout()
plt.show()
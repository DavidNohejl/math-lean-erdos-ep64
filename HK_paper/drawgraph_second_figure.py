"""
Draws figure 2 of Heckman-Krakovski (2013)
"""
import matplotlib.pyplot as plt

def build_patch_algorithmic(seq):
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

    # 1. Special Case: Small standalone / 3-5-3 family (no vertical side walls on 3)
    if seq in [(3,), (3, 5), (3, 5, 3)]:
        add_edge((0, 0), (0.9, 0), is_base=True)
        add_edge((0, 0), (0.45, 0.75))
        add_edge((0.9, 0), (0.45, 0.75))
        labels.append((0.45, 0.25, "3"))
        if len(seq) >= 2:
            add_edge((0.9, 0), (1.5, 0), is_base=True)
            add_chain([(0.45, 0.75), (1.0, 1.05), (1.5, 0.75), (1.5, 0)])
            labels.append((1.15, 0.32, "5"))
        if len(seq) == 3:
            add_edge((1.5, 0), (2.0, 0), is_base=True)
            add_edge((1.5, 0.75), (2.0, 0))
            labels.append((1.65, 0.25, "3"))
        return edges, base_edges, vertices, labels

    # 2. General State-Machine Scanner for all other patches
    x = 0.0
    top_overhang = None  # Tracks (x_top, 1.0) when a previous block leaves an upper corner open
    i, n = 0, len(seq)

    while i < n:
        f = seq[i]

        # --- RULE A: Composite (6, 3, 6) core at start ---
        if i == 0 and seq[:3] == (6, 3, 6):
            add_chain([(0, 0), (0.6, 0), (1.6, 0), (2.2, 0)], is_base=True)
            add_edge((0, 0), (0, 1.0))
            add_edge((2.2, 0), (2.2, 1.0))
            add_chain([(0, 1.0), (0.55, 1.0), (1.1, 1.0), (1.65, 1.0), (2.2, 1.0)])
            add_edge((0.6, 0), (1.1, 0.7))
            add_edge((1.6, 0), (1.1, 0.7))
            add_edge((1.1, 0.7), (1.1, 1.0))
            labels.extend([(0.35, 0.32, "6"), (1.1, 0.25, "3"), (1.85, 0.32, "6")])
            x = 2.2
            top_overhang = (2.2, 1.0)
            i += 3

        # --- RULE B: Leading (5, 3) before a 9 ---
        elif i == 0 and seq[:3] == (5, 3, 9):
            add_chain([(0, 0), (0.6, 0), (1.1, 0)], is_base=True)
            add_edge((0, 0), (0, 0.5))
            add_edge((0, 0.5), (1.1, 1.0))
            add_edge((0.6, 0), (1.1, 0.5))
            labels.extend([(0.4, 0.28, "5"), (0.92, 0.2, "3")])
            x = 1.1
            i += 2

        # --- RULE C: 9-face (always 9 vertices: 2 base, 2 mid-wall, 5 top rail) ---
        elif f == 9:
            w = 1.2
            add_edge((x, 0), (x + w, 0), is_base=True)
            add_chain([(x, 0), (x, 0.5), (x, 1.0)])
            add_chain([(x + w, 0), (x + w, 0.5), (x + w, 1.0)])
            add_chain([(x + k * (w / 4.0), 1.0) for k in range(5)])
            labels.append((x + 0.5 * w, 0.32, "9"))
            x += w
            top_overhang = (x, 1.0)
            i += 1

        # --- RULE D: 3-face (Wedge connected to mid-wall (x, 0.5)) ---
        elif f == 3:
            w = 0.5
            add_edge((x, 0), (x + w, 0), is_base=True)
            if i == 0:
                add_edge((x, 0), (x + w, 0.5))
                add_edge((x + w, 0), (x + w, 0.5))
                labels.append((x + 0.65 * w, 0.2, "3"))
            else:
                add_edge((x, 0.5), (x + w, 0))
                labels.append((x + 0.35 * w, 0.2, "3"))
                # If a turret 6 just ended before an interior 3, pass its roof corner as overhang
                if seq[i - 1] == 6 and i < n - 1 and top_overhang is None:
                    top_overhang = (x - 0.25, 1.0)
            x += w
            i += 1

        # --- RULE E: 6-face or 5-face ---
        elif f in (5, 6):
            has_next = (i < n - 1)
            if top_overhang is None:
                # Turret Style (symmetric between mid-walls (x, 0.5) and (x+1, 0.5))
                w = 1.0
                add_edge((x, 0), (x + w, 0), is_base=True)
                add_edge((x, 0), (x, 0.5))
                add_edge((x + w, 0), (x + w, 0.5))
                if f == 6:
                    add_chain([(x, 0.5), (x + 0.25, 1.0), (x + 0.75, 1.0), (x + w, 0.5)])
                else:
                    add_chain([(x, 0.5), (x + 0.5, 1.0), (x + w, 0.5)])
                labels.append((x + 0.5 * w, 0.32, str(f)))
                x += w
            else:
                # Overhung Style (bridging from top_overhang=(ox, 1.0))
                ox, oy = top_overhang
                w = 0.8 if (f == 5 and not has_next) else 0.75
                add_edge((x, 0), (x + w, 0), is_base=True)
                # Count already committed vertices on the left boundary:
                # If ox == x (direct vertical wall), left side has 2 vertices: (x,0) and (x,1).
                # If ox < x (slanted 3 below it), left side has 3 vertices: (x,0), (ox_mid, 0.5), and (ox, 1.0).
                left_verts = 2 if abs(ox - x) < 1e-3 else 3
                needed = f - left_verts  # Remaining vertices to place on top/right boundary

                if needed == 2:
                    # e.g. terminal 5 after (9, 3)
                    add_edge((x + w, 0), (x + w, 0.5))
                    add_edge((ox, 1.0), (x + w, 0.5))
                    top_overhang = None
                elif needed == 3:
                    if not has_next and f == 5:
                        # Beveled terminal 5 after (6, 3, 6)
                        add_chain([(ox, 1.0), (x + 0.5 * w, 1.0), (x + w, 0.5), (x + w, 0)])
                        top_overhang = None
                    else:
                        # Full vertical right wall with mid-vertex: (x+w, 0), (x+w, 0.5), (x+w, 1.0)
                        add_chain([(x + w, 0), (x + w, 0.5), (x + w, 1.0)])
                        add_edge((ox, 1.0), (x + w, 1.0))
                        top_overhang = (x + w, 1.0)
                elif needed == 4:
                    # Full vertical right wall with mid-vertex AND 1 intermediate dot on top rail
                    add_chain([(x + w, 0), (x + w, 0.5), (x + w, 1.0)])
                    add_chain([(ox, 1.0), (0.5 * (ox + x + w), 1.0), (x + w, 1.0)])
                    top_overhang = (x + w, 1.0)

                labels.append((x + 0.5 * w, 0.32, str(f)))
                x += w
            i += 1

    return edges, base_edges, vertices, labels


# Render all 20 configurations
configs = [
    (3,), (3, 5), (5,), (3, 5, 3), (6, 3, 6), (6, 3, 6, 5),
    (3, 6, 6, 3), (3, 5, 6, 3), (6, 3, 6, 6, 3), (6, 3, 6, 5, 3),
    (3, 6), (3, 6, 5), (9, 3, 5, 3), (3, 9, 3, 5, 3),
    (3, 9, 3, 5), (5, 3, 9, 3, 5), (3, 6, 6, 3, 6, 6, 3),
    (3, 6, 5, 6, 3), (9, 3, 6), (3, 9, 3, 6)
]

fig, axes = plt.subplots(5, 4, figsize=(16, 11))
for ax, seq in zip(axes.flat, configs):
    edges, base_edges, vertices, labels = build_patch_algorithmic(seq)
    for p1, p2 in edges:
        ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color='black', lw=1.1)
    for p1, p2 in base_edges:
        ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color='black', lw=3.0)
    vx, vy = zip(*vertices)
    ax.scatter(vx, vy, color='black', s=20, zorder=5)
    for lx, ly, txt in labels:
        ax.text(lx, ly, txt, fontsize=10, ha='center', va='center', fontfamily='serif')
    ax.set_aspect('equal')
    ax.axis('off')

plt.subplots_adjust(wspace=0.15, hspace=0.35)
plt.show()
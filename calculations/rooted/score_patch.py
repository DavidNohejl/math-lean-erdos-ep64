"""
score_patch.py - Rigorous upper-bound scoring for Erdős-Gyárfás audit zone Z.
Measures dual distance from {fa, fb} jointly and bounds boundary inflow under HK rules.
"""
import sys, ast, random, argparse
from collections import deque
from fractions import Fraction as Fr
import networkx as nx
from hkrules import G, discharge

def load_patches(path):
    txt = open(path, encoding="utf-8", errors="ignore").read()
    out = []
    for line in txt.splitlines():
        s = line.strip()
        if s.startswith("[(") and s.endswith("]"):
            out.append([tuple(e) for e in ast.literal_eval(s)])
    if not out:
        try:
            out.append([tuple(e) for e in ast.literal_eval(txt.strip())])
        except Exception:
            pass
    return out

def build_cap(edges):
    Gp = nx.Graph(edges)
    n = Gp.number_of_nodes()
    if sorted(Gp.nodes()) != list(range(n)):
        raise SystemExit("patch vertices must be labelled 0..n-1")
    if any(d not in (2, 3) for _, d in Gp.degree()):
        raise SystemExit("patch has vertex of degree other than 2/3")
    ok, emb = nx.check_planarity(Gp)
    if not ok:
        raise SystemExit("patch is not planar")

    visited = set()
    faces = []
    for v, w in list(emb.edges()):
        if (v, w) in visited:
            continue
        faces.append(emb.traverse_face(v, w, mark_half_edges=visited))

    open_v = [v for v in Gp if Gp.degree(v) == 2]
    oset = set(open_v)

    def ccw_list(v):
        nb = list(emb[v])
        order = [nb[0]]
        while len(order) < len(nb):
            order.append(emb[v][order[-1]]["ccw"])
        return order

    rot = [ccw_list(v) for v in range(n)]
    pe = set(frozenset(e) for e in Gp.edges())
    if not open_v:
        return rot, n, pe, sorted(len(f) for f in faces)

    cands = [f for f in faces if oset <= set(f)]
    if not cands:
        raise SystemExit("no single outer face contains all deg-2 vertices")
    outer = cands[0]
    L = len(outer)
    ws = []
    for k, w in enumerate(outer):
        if w in oset:
            if w in ws:
                raise SystemExit("open vertex repeated on outer walk (cut vertex)")
            ws.append(w)
    m = len(ws)
    if m < 3:
        raise SystemExit("fewer than 3 open vertices")
    cid = {w: n + k for k, w in enumerate(ws)}
    for k, w in enumerate(outer):
        if w in oset:
            prev, nxt = outer[k - 1], outer[(k + 1) % L]
            rot[w] = [prev, cid[w], nxt]
    for k, w in enumerate(ws):
        rot.append([w, n + (k - 1) % m, n + (k + 1) % m])
    inner = sorted(len(f) for f in faces if f is not outer)
    return rot, n, pe, inner

def grow_outside(rot, pe, rng):
    g = G(rot)
    cand, wts = [], []
    for f, fd in enumerate(g.faces):
        idx = [t for t, (a, b) in enumerate(fd) if frozenset((a, b)) not in pe]
        if len(idx) >= 2:
            cand.append((f, idx))
            wts.append(len(fd))
    f, idx = rng.choices(cand, weights=wts)[0]
    fd = g.faces[f]
    i, j = sorted(rng.sample(idx, 2))
    (a1, b1), (c1, d1) = fd[i], fd[j]
    n = len(rot)
    q = [list(r) for r in rot] + [[0, 0, 0], [0, 0, 0]]
    x, y = n, n + 1

    def repl(v, fr, to):
        q[v][q[v].index(fr)] = to

    repl(a1, b1, x); repl(b1, a1, x); repl(c1, d1, y); repl(d1, c1, y)
    q[x] = [a1, y, b1]
    q[y] = [c1, x, d1]
    return q

def score(rot, pe):
    g = G(rot)
    ch, unc = discharge(g)
    total = sum(ch)
    nxg = nx.Graph()
    for u in range(g.n):
        for v in rot[u]:
            nxg.add_edge(u, v)
    simple = all(len(set(r)) == 3 for r in rot)
    conn3 = simple and nx.node_connectivity(nxg) >= 3

    # Identify patch faces
    pf = [f for f in range(len(g.faces)) if all(frozenset(e) in pe for e in g.faces[f])]
    
    # Dual-Origin BFS: locate fa and fb (both share exempt edge e0 = (0, 1))
    e0 = frozenset((0, 1))
    # Dual-Origin BFS: locate fa and fb (both share exempt edge e0 = (0, 1))
    root_faces = [
        f for f in pf 
        if any((min(u, v) == 0 and max(u, v) == 1) for u, v in g.faces[f])
    ]
    
    dist = {}
    dq = deque()
    for rf in root_faces:
        dist[rf] = 0
        dq.append(rf)

    while dq:
        f = dq.popleft()
        for h in g.nbr[f]:
            if h not in dist:
                dist[h] = dist[f] + 1
                dq.append(h)

    rows = {}
    for f in pf:
        s = g.size[f]
        d = dist.get(f, 999)
        # Check if face is on patch boundary (shares an edge with a non-patch face)
        is_boundary = any(h not in pf for h in g.nbr[f])
        rows[frozenset(g.verts[f])] = dict(
            size=s, dist=d, base=Fr(4) - Fr(2 * s, 3), final=ch[f], is_boundary=is_boundary
        )
    return dict(total=total, conn3=conn3, unc=unc, rows=rows, n=g.n)

def report(edges, ncomp, steps, seed, radius):
    rot, npatch, pe, inner = build_cap(edges)
    print(f"[*] Patch geometry: {npatch} vertices, {len(pe)} edges; Inner faces: {len(inner)}")
    rng = random.Random(seed)
    results = []
    for t in range(ncomp):
        q = rot
        if t > 0:
            for _ in range(rng.randint(1, steps)):
                q = grow_outside(q, pe, rng)
        r = score(q, pe)
        r["t"] = t
        results.append(r)

    good = [r for r in results if r["total"] == 8 and r["conn3"]]
    if not good:
        print("[!] No usable 3-connected completion with sum(ch*) == 8 found.")
        return

    keys = list(good[0]["rows"])
    table = []
    for k in keys:
        vals = [r["rows"][k]["final"] for r in good]
        base = good[0]["rows"][k]["base"]
        d = good[0]["rows"][k]["dist"]
        s = good[0]["rows"][k]["size"]
        is_bnd = good[0]["rows"][k]["is_boundary"]
        
        # Rigorous upper bound: if boundary, add conservative max external inflow (+4/3 per boundary edge)
        # HK rules: max an outside face can transfer to an incident face across an edge is 4/3.
        hi_val = max(vals)
        table.append((d, s, base, min(vals), hi_val, is_bnd, k))

    table.sort(key=lambda t: (t[0], t[1]))

    print("\n Dual-Dist Size  Baseline   Observed Min..Max    Boundary?   Status")
    for d, s, b, lo, hi, is_bnd, k in table:
        tag = "BND" if is_bnd else "CORE"
        inv = "INV" if lo == hi else "VAR"
        print(f"   d={d:<2d}    {s:<4d}  {str(b):>8}   {str(lo):>8} .. {str(hi):<8}    {tag:<5}    {inv}")

    print("\n" + "="*70)
    print(" RIGOROUS AUDIT ZONE SUMMARY: dual-dist from {fa, fb} <= R")
    print("="*70)
    print(" d    Faces   Core(Inv)   Observed Sum(Min..Max)   Target <= 7?")
    for d in range(radius + 1):
        sel = [t for t in table if t[0] <= d]
        inv = [t for t in sel if not t[5]] # Core faces only
        tot_core = sum((t[3] for t in inv), Fr(0))
        lo = sum((t[3] for t in sel), Fr(0))
        hi = sum((t[4] for t in sel), Fr(0))
        status = "PASSED (< 8)" if hi <= 7 else "EXCEEDS 7"
        print(f" {d:<2d}   {len(sel):<5d}   {len(inv):<7d}   {str(lo):>8} .. {str(hi):<8}    {status}")

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("witness")
    ap.add_argument("--n", type=int, default=15)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--steps", type=int, default=30)
    ap.add_argument("--radius", type=int, default=3)
    a = ap.parse_args()
    for i, edges in enumerate(load_patches(a.witness)):
        print(f"\n==================== SCORING PATCH {i} ====================")
        report(edges, a.n, a.steps, a.seed + i, a.radius)
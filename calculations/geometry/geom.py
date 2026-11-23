"""geom.py - explicit geometry of a chain of faces consecutive on a large face f, incl. the '5^3' attachments,
and the EXACT set of extensions {|C|-|f|} of cycles C obtainable as  f  xor  (sum of a subset of the patch faces).

Inferred meaning of '5^3' (paper figures are not available; evidence in the notes):
  a 5-face adjacent to f that carries one extra 3-face r (NOT adjacent to f) glued on one of its two 'bottom' edges.
  r must not touch the chain 3-face next to that 5-face (Cor 2.3(1): no adjacent 3-faces), so r sits on the bottom edge
  on the side AWAY from the neighbouring chain 3-face; every 5^3 type in HK's list has such a neighbour, so the side is forced.
"""
import itertools, re, sys

class UF:
    def __init__(s): s.p = {}
    def f(s, a):
        s.p.setdefault(a, a)
        while s.p[a] != a:
            s.p[a] = s.p[s.p[a]]; a = s.p[a]
        return a
    def u(s, a, b): s.p[s.f(a)] = s.f(b)

def parse(name):
    """'(6,3,6,5^3)' -> [(6,False),(3,False),(6,False),(5,True)]  (True = carries an attached 3-face)"""
    m = re.fullmatch(r"\(([\d,\^]+)\)", name)
    if not m: return None
    out = []
    for t in m.group(1).split(","):
        out.append((int(t.split("^")[0]), "^" in t))
    return out

def build(spec, attside=None):
    if isinstance(spec, dict):
        return build_stack(spec)
    """spec: list of (size, attached) along f.  Returns dict(faces=[cycles], P=[x0..xm], f_edges_in_patch)."""
    m = len(spec)
    uf = UF()
    X = [("x", i) for i in range(m + 1)]; Y = [("y", i) for i in range(m + 1)]
    sizes = [s for s, _ in spec]
    inner = {}
    for i, s in enumerate(sizes):
        if s == 3: uf.u(Y[i], Y[i + 1]); inner[i] = []
        else: inner[i] = [("q", i, j) for j in range(s - 4)]
    for i, s in enumerate(sizes):
        if s == 3 and 0 < i < m - 1: uf.u(inner[i - 1][-1], inner[i + 1][0])
    extra = []   # attached triangles
    for i, (s, att) in enumerate(spec):
        if not att: continue
        assert s == 5
        l3 = i > 0 and sizes[i - 1] == 3; r3 = i < m - 1 and sizes[i + 1] == 3
        if attside and i in attside: side = attside[i]
        elif l3 and r3: raise ValueError("5^3 between two 3-faces")
        elif r3: side = "L"
        elif l3: side = "R"
        else: raise ValueError("ambiguous 5^3 side (no neighbouring 3-face): give attside")
        p = inner[i][0]; w = ("w", i)
        if side == "R":        # chain 3-face on the left (i-1); N = face i-2 passes through p and then w
            extra.append([Y[i + 1], p, w])
            if i + 1 < m: uf.u(w, inner[i + 1][0])
            n_ = i - 2
            if l3 and n_ >= 0:
                uf.u(w, inner[n_][-2] if len(inner[n_]) >= 2 else Y[n_])
        else:                  # chain 3-face on the right (i+1); N = face i+2
            extra.append([Y[i], p, w])
            if i > 0: uf.u(w, inner[i - 1][-1])
            n_ = i + 2
            if r3 and n_ < m:
                uf.u(w, inner[n_][1] if len(inner[n_]) >= 2 else Y[n_ + 1])
    ids = {}
    def vid(v):
        r = uf.f(v)
        if r not in ids: ids[r] = len(ids)
        return ids[r]
    faces = []
    for i, s in enumerate(sizes):
        if s == 3: cyc = [vid(X[i]), vid(X[i + 1]), vid(Y[i])]
        else: cyc = [vid(X[i]), vid(X[i + 1]), vid(Y[i + 1])] + [vid(q) for q in reversed(inner[i])] + [vid(Y[i])]
        assert len(cyc) == s and len(set(cyc)) == s, (spec, i, cyc)
        faces.append(cyc)
    for t in extra:
        c = [vid(v) for v in t]; assert len(set(c)) == 3; faces.append(c)
    P = [vid(x) for x in X]
    # degree sanity: every vertex has degree <= 3 in the patch
    deg = {}
    es = set()
    for c in faces:
        for a, b in zip(c, c[1:] + c[:1]): es.add(frozenset((a, b)))
    for e in es:
        for v in e: deg[v] = deg.get(v, 0) + 1
    assert max(deg.values()) <= 3, ("degree>3", spec, deg)
    return dict(faces=faces, P=P, n=len(ids), inner={i: [vid(q) for q in inner[i]] for i in inner})

def omega(spec, attside=None, ext_len=40):
    """Exact set of extensions of simple cycles f xor (subset of faces), f = P + ext_len extra vertices."""
    g = build(spec, attside)
    P = g["P"]; n = g["n"]
    ev = [n + j for j in range(ext_len)]
    fc = P + ev
    fedges = {frozenset((a, b)) for a, b in zip(fc, fc[1:] + fc[:1])}
    fe = [ {frozenset((a, b)) for a, b in zip(c, c[1:] + c[:1])} for c in g["faces"] ]
    out = set()
    nf = len(fe)
    for r in range(nf + 1):
        for sel in itertools.combinations(range(nf), r):
            E = set(fedges)
            for i in sel: E ^= fe[i]
            deg = {}
            for e in E:
                for v in e: deg[v] = deg.get(v, 0) + 1
            if any(d != 2 for d in deg.values()): continue
            # connected?
            adj = {}
            for e in E:
                a, b = tuple(e); adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
            st = [next(iter(adj))]; seen = {st[0]}
            while st:
                v = st.pop()
                for w in adj[v]:
                    if w not in seen: seen.add(w); st.append(w)
            if len(seen) != len(adj): continue
            out.add(len(E) - len(fedges))
    return out

if __name__ == "__main__":
    import os
    _here = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, _here)
    sys.path.insert(0, os.path.abspath(os.path.join(_here, "..", "ilp")))
    import ilps, hk_exact as H
    bad = 0
    print(f"{'type':<22}{'Lemma 4.1 Omega':<26}{'geometry Omega':<30}status")
    for cd in ilps.CLUSTER_DATA:
        name = cd[0]
        if name in H.PSEUDO_CHAINS or name == "(3)^4/3" or "_" in name or name in ("(5)",): continue
        spec = parse(name)
        if spec is None: continue
        if not cd[3] and name != "(3,6)": pass
        om = omega(spec)
        lem = set(cd[5])
        st = "equal" if om == lem else ("lemma subset of geom" if lem <= om else "LEMMA NOT ACHIEVED")
        if om != lem: bad += 1
        print(f"{name:<22}{str(sorted(lem)):<26}{str(sorted(om)):<30}{st}")
    print("mismatches:", bad)


def inner_cycle_lengths(spec, attside=None):
    """Lengths of all simple cycles in the patch alone (union of its faces, f NOT included)."""
    g = build(spec, attside)
    fe = [{frozenset((a, b)) for a, b in zip(c, c[1:] + c[:1])} for c in g["faces"]]
    nf = len(fe); out = set()
    for r in range(1, nf + 1):
        for sel in itertools.combinations(range(nf), r):
            E = set()
            for i in sel: E ^= fe[i]
            if not E: continue
            deg = {}
            for e in E:
                for v in e: deg[v] = deg.get(v, 0) + 1
            if any(d != 2 for d in deg.values()): continue
            adj = {}
            for e in E:
                a, b = tuple(e); adj.setdefault(a, []).append(b); adj.setdefault(b, []).append(a)
            st = [next(iter(adj))]; seen = {st[0]}
            while st:
                v = st.pop()
                for w in adj[v]:
                    if w not in seen: seen.add(w); st.append(w)
            if len(seen) == len(adj): out.add(len(E))
    return out

def forbidden(spec, attside=None):
    return bool(inner_cycle_lengths(spec, attside) & {4, 8, 16, 32, 64, 128})


def build_stack(spec):
    """Stacked cluster (6^3 6)-family: spec = {"pre":[(s,att)..], "rest":[...], "cap":6|9}.
    Faces L,R (both 6) are consecutive on f at chain positions len(pre), len(pre)+1; a 3-face U sits on the L/R spoke end
    (u=Y1, a=L's neighbour of u, b=R's neighbour of u, U={u,a,b}); the cap C (size cap) is adjacent to L, R and U:
    C = l_a, l_b, r_a, r_b + (cap-4) new vertices.  Reproduces V,E of (6;6/3;6)=12,15 and (6;9/3;6)=15,18 (script values)."""
    pre, rest, cap = spec.get("pre", []), spec.get("rest", []), spec["cap"]
    i0 = len(pre)
    g = build(list(pre) + [(6, False), (6, False)] + list(rest))
    la, lb = g["inner"][i0][0], g["inner"][i0][-1]
    ra, rb = g["inner"][i0 + 1][0], g["inner"][i0 + 1][-1]
    # u = apex Y1 : the vertex adjacent to lb and ra on the shared spoke; recover it from L's cycle
    Lc = g["faces"][i0]
    u = Lc[Lc.index(lb) - 1]            # L = X0,X1,Y1,lb,la,Y0  (inner reversed after Y1)
    n = g["n"]; new = list(range(n, n + cap - 4))
    U = [u, lb, ra]
    C = [la, lb, ra, rb] + new
    g2 = dict(g); g2["faces"] = g["faces"] + [U, C]; g2["n"] = n + len(new)
    return g2

STACK = {  # name -> (rest, cap)
    "(6^_3_6)": ([], 6), "(6^_3_6,5)": ([(5, False)], 6), "(6^_3_6,5,3)": ([(5, False), (3, False)], 6),
    "(6^_3_6,6,3)": ([(6, False), (3, False)], 6), "(6^_9_6)": ([], 9)}
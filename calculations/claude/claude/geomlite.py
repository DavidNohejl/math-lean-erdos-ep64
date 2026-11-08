"""Verbatim extract of geom.py (project doc claude/geom.py): UF, parse, build, build_stack, STACK."""
import re
 
class UF:
    def __init__(s): s.p = {}
    def f(s, a):
        s.p.setdefault(a, a)
        while s.p[a] != a:
            s.p[a] = s.p[s.p[a]]; a = s.p[a]
        return a
    def u(s, a, b): s.p[s.f(a)] = s.f(b)
 
def parse(name):
    m = re.fullmatch(r"\(([\d,\^]+)\)", name)
    if not m: return None
    out = []
    for t in m.group(1).split(","):
        out.append((int(t.split("^")[0]), "^" in t))
    return out
 
def build(spec, attside=None):
    if isinstance(spec, dict):
        return build_stack(spec)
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
    extra = []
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
        if side == "R":
            extra.append([Y[i + 1], p, w])
            if i + 1 < m: uf.u(w, inner[i + 1][0])
            n_ = i - 2
            if l3 and n_ >= 0:
                uf.u(w, inner[n_][-2] if len(inner[n_]) >= 2 else Y[n_])
        else:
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
    deg = {}
    es = set()
    for c in faces:
        for a, b in zip(c, c[1:] + c[:1]): es.add(frozenset((a, b)))
    for e in es:
        for v in e: deg[v] = deg.get(v, 0) + 1
    assert max(deg.values()) <= 3, ("degree>3", spec, deg)
    return dict(faces=faces, P=P, n=len(ids), inner={i: [vid(q) for q in inner[i]] for i in inner})
 
def build_stack(spec):
    pre, rest, cap = spec.get("pre", []), spec.get("rest", []), spec["cap"]
    i0 = len(pre)
    g = build(list(pre) + [(6, False), (6, False)] + list(rest))
    la, lb = g["inner"][i0][0], g["inner"][i0][-1]
    ra, rb = g["inner"][i0 + 1][0], g["inner"][i0 + 1][-1]
    Lc = g["faces"][i0]
    u = Lc[Lc.index(lb) - 1]
    n = g["n"]; new = list(range(n, n + cap - 4))
    U = [u, lb, ra]
    C = [la, lb, ra, rb] + new
    g2 = dict(g); g2["faces"] = g["faces"] + [U, C]; g2["n"] = n + len(new)
    return g2
 
STACK = {"(6^_3_6)": ([], 6)}
 
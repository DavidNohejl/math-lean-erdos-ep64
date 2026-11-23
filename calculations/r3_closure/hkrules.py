from fractions import Fraction as Fr
from collections import defaultdict

class G:
    def __init__(self, rot):
        self.rot = rot; self.n = len(rot)
        self.faces = []
        self.fdarts = []
        he = {}
        seen = set()
        for u in range(self.n):
            for v in rot[u]:
                if (u, v) in seen: continue
                darts = []; a, b = u, v
                while (a, b) not in seen:
                    seen.add((a, b)); darts.append((a, b))
                    r = rot[b]; i = r.index(a)
                    c = r[(i - 1) % len(r)]
                    a, b = b, c
                fid = len(self.faces)
                self.faces.append([d[0] for d in darts]); self.fdarts.append(darts)
                for d in darts: he[d] = fid
        self.he = he
        self.size = [len(f) for f in self.faces]
        self.nf = len(self.faces)
        self.nbr = [set() for _ in range(self.nf)]
        for (a, b), f in he.items():
            self.nbr[f].add(he[(b, a)])
        self.verts = [set(f) for f in self.faces]
        self.inc = [[he[(v, w)] for w in rot[v]] for v in range(self.n)]

    def across(self, f):
        return [(self.he[(b, a)], (a, b)) for (a, b) in self.fdarts[f]]

def discharge(g, strict_unc=True):
    S = g.size
    ch = [Fr(4 - S[f]) for f in range(g.nf)]
    unc = []
    def send(a, b, x):
        ch[a] -= x; ch[b] += x
    def is3at(v):
        return any(S[f] == 3 for f in g.inc[v])
    for f in range(g.nf):
        if S[f] == 3:
            nb = [x for x, _ in g.across(f)]
            sz = sorted(S[x] for x in nb)
            if all(s >= 11 for s in sz) or (sz[0] == 10 and sz[1] == 10 and sz[2] >= 10):
                for x in nb: send(f, x, Fr(1, 3))
                continue
            if sz[0] == 10 and sz[1] >= 11:
                for x in nb: send(f, x, Fr(1, 5) if S[x] == 10 else Fr(2, 5))
                continue
            if sz[0] == 9 and sz[1] >= 11:
                for x in nb:
                    if S[x] >= 11: send(f, x, Fr(1, 2))
                continue
            if sz[0] == 5 and sz[1] >= 10:
                f1 = next(x for x in nb if S[x] == 5); others = [x for x in nb if x != f1]
                gs = [h for h in g.nbr[f1] if S[h] == 3 and h != f]
                if not gs:
                    for x in others: send(f, x, Fr(1, 2))
                else:
                    gg = gs[0]
                    if len(gs) > 1: unc.append(("rule4: 5-face with 3 faces adjacent", f))
                    d2 = not (g.verts[others[0]] & g.verts[gg]); d3 = not (g.verts[others[1]] & g.verts[gg])
                    if d2 and not d3: send(f, others[0], Fr(5, 6)); send(f, others[1], Fr(1, 6))
                    elif d3 and not d2: send(f, others[1], Fr(5, 6)); send(f, others[0], Fr(1, 6))
                    else: unc.append(("rule4b: disjointness not exactly one", f, d2, d3))
                continue
            if sz[0] == 5 and sz[1] == 9 and sz[2] >= 11:
                f1 = next(x for x in nb if S[x] == 5); f2 = next(x for x in nb if S[x] == 9); f3 = next(x for x in nb if S[x] >= 11)
                gg = [h for h in g.nbr[f1] if S[h] == 3 and h != f and h in g.nbr[f2]]
                if gg: send(f, f3, Fr(1))
                else: send(f, f2, Fr(1, 6)); send(f, f3, Fr(5, 6))
                continue
            if sz[0] == 6 and sz[1] >= 9:
                f1 = next(x for x in nb if S[x] == 6); o = [x for x in nb if x != f1]
                if sorted(S[x] for x in o)[0] == 9 and sorted(S[x] for x in o)[1] >= 11:
                    for x in o: send(f, x, Fr(1, 6) if S[x] == 9 else Fr(5, 6))
                elif all(S[x] >= 10 for x in o):
                    for x in o: send(f, x, Fr(1, 2))
                else: unc.append(("rule6: (6,9,10)", f))
                continue
            if sz[0] == 6 and sz[1] == 6 and sz[2] >= 9:
                f1 = next(x for x in nb if S[x] >= 9)
                if S[f1] >= 10: send(f, f1, Fr(4, 3))
                else:
                    six = [x for x in nb if S[x] == 6]
                    v = next(w for w in g.faces[f] if all(w in g.verts[s] for s in six))
                    spoke = [w for w in g.rot[v] if w not in g.verts[f]][0]
                    gg = [h for h in g.inc[spoke] if h not in six]
                    send(f, f1, Fr(2, 3))
                    if len(gg) != 1: unc.append(("rule7b: semi-adjacent face ambiguous", f))
                    elif S[gg[0]] >= 7: send(f, gg[0], Fr(2, 3))
                continue
            if sz == [6, 6, 6]:
                sp = {}
                for v in g.faces[f]:
                    w = [w for w in g.rot[v] if w not in g.verts[f]][0]
                    two = set(h for h in g.inc[v] if h != f)
                    for h in g.inc[w]:
                        if h not in two and h != f: sp[h] = 1
                for h in sp:
                    if S[h] >= 9: send(f, h, Fr(1))
                continue
        elif S[f] == 5:
            across = g.across(f); nb = [x for x, _ in across]; sz = [S[x] for x in nb]
            has3 = 3 in sz
            if not has3 and sum(1 for s in sz if s >= 7) >= 2:
                for x in nb:
                    if S[x] >= 7: send(f, x, Fr(1, 3))
                continue
            if sorted(sz)[:4] == [6, 6, 6, 6] and max(sz) >= 10:
                x = next(x for x in nb if S[x] >= 10); send(f, x, Fr(2, 3)); continue
            if sz == [6] * 5:
                sp = set()
                for v in g.faces[f]:
                    w = [w for w in g.rot[v] if w not in g.verts[f]][0]
                    two = set(h for h in g.inc[v] if h != f)
                    for h in g.inc[w]:
                        if h not in two and h != f: sp.add(h)
                for h in sp:
                    if S[h] >= 10: send(f, h, Fr(1, 6))
                continue
    for v in range(g.n):
        fs = g.inc[v]; ss = sorted(S[f] for f in fs)
        def give(face, x): ch[face] += x
        if ss[0] == 3 and ss[1] >= 9 and ss[2] >= 9:
            for f in fs:
                if S[f] >= 9: give(f, Fr(1, 2))
        elif ss[0] == 3 and ss[1] == 6 and ss[2] >= 9:
            for f in fs:
                if S[f] == 6: give(f, Fr(1, 3))
                elif S[f] >= 9: give(f, Fr(2, 3))
        elif ss[0] == 3 and ss[1] == 5 and ss[2] >= 9:
            f5 = next(f for f in fs if S[f] == 5); fb = next(f for f in fs if S[f] >= 9)
            n3 = sum(1 for h in g.nbr[f5] if S[h] == 3)
            if n3 >= 2 and all(is3at(w) for w in g.rot[v]):
                give(fb, Fr(2, 3)); give(f5, Fr(1, 3))
            else: give(fb, Fr(1))
        else:
            for f in fs: give(f, Fr(1, 3))
    return ch, unc

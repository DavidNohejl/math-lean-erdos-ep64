import os
import sys, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
import hkrules
from hkrules import G

def parse(path):
    leaves = []; cur = None
    for ln in open(path):
        ln = ln.strip()
        if ln.startswith("LEAF"):
            cur = {}
            m = re.search(r"nL=(\d+)", ln); cur["nL"] = int(m.group(1)) if m else None
        elif ln.startswith("EDGES"):
            cur["edges"] = [tuple(map(int, t.split("-"))) for t in ln.split()[1:]]
        elif ln.startswith("FACES"):
            cur['faces'] = [(int(a), int(b), list(map(int, c.split(',')))) for a, b, c in re.findall(r'\[(\d+),(\d+):([\d,]+)\]', ln)]
        elif ln.startswith("BOUNDARY"):
            cur['B'] = [tuple(map(int, t.split(':'))) for t in ln.split()[1:]]
        elif ln == "END": leaves.append(cur)
    return leaves

def orient(faces):
    fs = [list(c) for _, _, c in faces]; done = {0}
    def darts(c): return {(c[i - 1], c[i]) for i in range(len(c))}
    D = {0: darts(fs[0])}
    while len(done) < len(fs):
        prog = False
        for i in range(len(fs)):
            if i in done: continue
            di = darts(fs[i]); rv = {(b, a) for a, b in di}
            share_same = any(d in D[j] for j in done for d in di)
            share_opp = any(d in D[j] for j in done for d in rv)
            if share_same or share_opp:
                if share_same: fs[i] = fs[i][::-1]
                D[i] = darts(fs[i]); done.add(i); prog = True
        assert prog
    return fs

def build(leaf):
    fs = orient(leaf['faces'])
    succ = {}; nb = {}
    for c in fs:
        k = len(c)
        for i in range(k):
            a, b, x = c[i - 1], c[i], c[(i + 1) % k]
            succ.setdefault(b, {})[a] = x; nb.setdefault(b, set()).update([a, x])
    rot = {}
    for v, N in nb.items():
        N = sorted(N); sc = succ[v]
        if len(N) == 2: rot[v] = N; continue
        order = None
        for st in N:
            o = [st]
            while True:
                nxt = [a for a, c in sc.items() if c == o[-1]]
                if not nxt or nxt[0] in o: break
                o.append(nxt[0])
            if len(o) == 3: order = o; break
        if order is None:
            (a, c), = sc.items(); t = [x for x in N if x not in (a, c)][0]; order = [c, a, t]
        rot[v] = order
    return rot

"""
score_leaf.py - Score a single leaf (or a list of leaves) using the Heckman-Krakovski (HK) rules.
"""

import os
import sys, re
sys.path.insert(0,'../hk')
from fractions import Fraction as Fr
import hkrules
from hkrules import G
 
def parse(path):
    leaves=[]; cur=None
    for ln in open(path):
        ln=ln.strip()
        if ln.startswith("LEAF"):
            cur={}
            m=re.search(r"nL=(\d+)",ln); cur["nL"]=int(m.group(1)) if m else None
        elif ln.startswith("EDGES"):
            cur["edges"]=[tuple(map(int,t.split("-"))) for t in ln.split()[1:]]
        elif ln.startswith("FACES"):
            cur['faces']=[(int(a),int(b),list(map(int,c.split(',')))) for a,b,c in re.findall(r'\[(\d+),(\d+):([\d,]+)\]',ln)]
        elif ln.startswith("BOUNDARY"):
            cur['B']=[tuple(map(int,t.split(':'))) for t in ln.split()[1:]]
        elif ln=="END": leaves.append(cur)
    return leaves
 
def orient(faces):
    fs=[list(c) for _,_,c in faces]; done={0}; changed=True
    def darts(c): return {(c[i-1],c[i]) for i in range(len(c))}
    D={0:darts(fs[0])}
    while len(done)<len(fs):
        prog=False
        for i in range(len(fs)):
            if i in done: continue
            di=darts(fs[i]); rv={(b,a) for a,b in di}
            share_same=any(d in D[j] for j in done for d in di)
            share_opp=any(d in D[j] for j in done for d in rv)
            if share_same or share_opp:
                if share_same: fs[i]=fs[i][::-1]
                D[i]=darts(fs[i]); done.add(i); prog=True
        assert prog
    return fs
 
def build(leaf):
    fs=orient(leaf['faces'])
    succ={}; nb={}
    for c in fs:
        k=len(c)
        for i in range(k):
            a,b,x=c[i-1],c[i],c[(i+1)%k]
            succ.setdefault(b,{})[a]=x; nb.setdefault(b,set()).update([a,x])
    rot={}
    for v,N in nb.items():
        N=sorted(N); sc=succ[v]
        # face traversal: (a,v)->(v,c) with c = predecessor of a in ccw list => ccw list has c before a: pred[a]=c
        if len(N)==2: rot[v]=N; continue
        order=None
        for st in N:
            o=[st]
            while True:
                # next in ccw = a such that sc[a]==o[-1]
                nxt=[a for a,c in sc.items() if c==o[-1]]
                if not nxt or nxt[0] in o: break
                o.append(nxt[0])
            if len(o)==3: order=o; break
            if len(o)==2 and len(sc)==1: pass
        if order is None:
            # only one corner known: a->v->c means ccw has c then a; third neighbour t placed after a (before c)
            (a,c),=sc.items(); t=[x for x in N if x not in (a,c)][0]; order=[c,a,t]
        rot[v]=order
    return rot
 
if __name__=="__main__":
    L=parse(sys.argv[1]); print(len(L),"leaves")
    lf=L[0]; rot=build(lf); print(rot)
 
import copy
def discharge_partial(g, outer):
    """hkrules.discharge with robust handling: returns ch, errs. outer face counts as size 14."""
    g.size[outer]=14
    S=g.size
    # run original, but vertex rules fail on deg-2 vertices: patch by temporarily padding
    import types
    src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'hkrules.py')).read()
    return None
 
def score(lf, caps, eps, verbose=False):
    rot=build(lf); g=G(rot)
    # identify outer face: the largest face
    outer=max(range(g.nf), key=lambda f:g.size[f]); 
    g.size[outer]=14
    for v in range(g.n):
        if len(rot[v])==2:
            pass
    return g,outer
 
_src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'hkrules.py')).read()
_src=_src.replace("    for v in range(g.n):\n        fs = g.inc[v]; ss","    for v in range(g.n):\n        if len(g.rot[v])<3: continue\n        fs = g.inc[v]; ss")
_src=_src.replace("    for f in range(g.nf):\n        if S[f] == 3:","    for f in range(g.nf):\n      try:\n        if S[f] == 3:")
_src=_src.replace("    # ---- vertex rules (12)-(15) ----","      except (IndexError,StopIteration): unc.append(('err',f))\n    # ---- vertex rules (12)-(15) ----")
_ns={}
exec(compile(_src,'hk_partial','exec'),_ns)
discharge_p=_ns['discharge']
 
CAP={3:Fr(1),5:Fr(2,3),6:Fr(0),7:Fr(4),9:Fr(7,3),10:Fr(2),11:Fr(2),12:Fr(0),13:Fr(0)}
def zone_sum(lf, eps, verbose=False):
    g,o=score(lf,None,None)
    ch,unc=discharge_p(g,False)
    fs=lf['faces']; tot=Fr(0); rows=[]
    for i,(s,d,c) in enumerate(fs):
        f=next(f for f in range(g.nf) if f!=o and set(c)==g.verts[f])
        exact = d<=1 and not any(len(g.rot[v])==2 for v in c)
        val = ch[f] if exact else CAP.get(s,Fr(4))
        # exact faces may also receive unknown inflow: ignored (flagged)
        tot+=val; rows.append((s,d,exact,val))
    return tot+eps, rows, unc
 
if __name__=="__main__":
    for lf in parse(sys.argv[1]):
        t,rows,unc=zone_sum(lf,Fr(2,3))
        print(float(t), [(s,d,'E' if e else 'c',str(v)) for s,d,e,v in rows if v!=0])
 
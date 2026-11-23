"""rho with local cycle facts whose certificate W subset of faces around f (f not in W):
 pair facts  (adjacent p,q): boundary of p u q has p+q-2 cycles: forbid p+q-2 in {4,8,16} for known classes: (3,3),(5,5),(3,7),(9,9)
 triple fact (path p-q-r, p,r nonadjacent): p+q+r-4 in {8,16}: (3,6,3) and sum20 triples of known sizes
Each is invalid only if its certificate contains fb (the face across e0)."""
from fractions import Fraction as Fr
import itertools, sys
from c0_unit import u, C
def bad_pair(p,q):
    return (p+q-2) in (4,8,16) and (p<11 and q<11)     # classes 3,5,6,7,9,10 are exact sizes; 11 = any>=11 (unknown)
def bad_triple(p,q,r):
    if max(p,q,r)>=11: return False
    return (p+q+r-4) in (8,16)
def rho(s, pair=True, triple=True):
    S=[(p,q) for p in C for q in C if not (pair and bad_pair(p,q)) and not (p==3 and q==3)]
    idx={x:i for i,x in enumerate(S)}; E=[]
    for (p,q) in S:
        for r in C:
            if (q,r) not in idx: continue
            if triple and bad_triple(p,q,r): continue
            E.append((idx[(p,q)],idx[(q,r)],u(s,p,q,r),(p,q,r)))
    n=len(S); D=[[None]*n for _ in range(n+1)]
    for v in range(n): D[0][v]=Fr(0)
    for k in range(1,n+1):
        for a,b,w,_ in E:
            if D[k-1][a] is not None and (D[k][b] is None or D[k-1][a]+w>D[k][b]): D[k][b]=D[k-1][a]+w
    best=None
    for v in range(n):
        if D[n][v] is None: continue
        m=min((D[n][v]-D[k][v])/(n-k) for k in range(n) if D[k][v] is not None)
        if best is None or m>best: best=m
    return best, max(E,key=lambda e:e[2])
for s in (9,10,11):
    for lab,kw in (("struct only",dict(pair=False,triple=False)),("+pair facts",dict(pair=True,triple=False)),("+pair+triple",dict(pair=True,triple=True))):
        b,um=rho(s,**kw); print(f"s={s if s<11 else '>=11'} {lab:14s} rho={b} ({float(b):.4f})  max unit {um[2]} at {um[3]}")

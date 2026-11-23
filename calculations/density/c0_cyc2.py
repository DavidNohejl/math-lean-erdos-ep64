"""rho_C(s): max cycle mean with (i) structural: no adjacent 3-faces
 (ii) local cycle facts, certificate = faces around f only (f not in W): pairs (5,5),(3,7),(9,9); triples (p,q,r) path with p+q+r-4 in {8,16}
 (iii) semi-sender facts: semi transfer at x_i needs a 3-face g_i adjacent to h_{i-1}=h_i=6. Then 2.3(3) (6-face adjacent to <=1 3-face, 8-cycle in a union of 3 faces around f):
       sigma_i=1 => h_{i-2}!=3, h_{i+1}!=3, sigma_{i-1}=sigma_{i+1}=0.
Weights x30 (integers)."""
import itertools, sys
from fractions import Fraction as Fr
from c0_unit import u, vg, semi, adj, C
from c0_cyc import bad_pair, bad_triple
def rho(s, local=True):
    def pair_bad(p,q): return (p==3 and q==3) or (local and bad_pair(p,q))
    St=[(a,b,c,sg) for a in C for b in C for c in C for sg in (0,1)
        if not pair_bad(a,b) and not pair_bad(b,c) and not (local and (bad_triple(a,b,c)))
        and (sg==0 or (b==6 and c==6 and a!=3 and semi(s,b,c)>0))]
    idx={x:i for i,x in enumerate(St)}
    E=[]
    for (a,b,c,sg) in St:
        for d in C:
            if pair_bad(c,d) or (local and bad_triple(b,c,d)): continue
            for sg2 in (0,1):
                t=(b,c,d,sg2)
                if t not in idx: continue
                if sg and (d==3 or sg2): continue
                w=vg(s,b,c)+(semi(s,b,c) if sg else 0)+adj(s,c,b,d)
                E.append((idx[(a,b,c,sg)],idx[t],int(w*30),(a,b,c,d,sg)))
    n=len(St); NEG=None
    D=[[NEG]*n for _ in range(n+1)]
    for v in range(n): D[0][v]=0
    for k in range(1,n+1):
        Dk=D[k]; Dp=D[k-1]
        for (x,y,w,_) in E:
            if Dp[x] is not None and (Dk[y] is None or Dp[x]+w>Dk[y]): Dk[y]=Dp[x]+w
    best=None
    for v in range(n):
        if D[n][v] is None: continue
        m=min(Fr(D[n][v]-D[k][v],n-k) for k in range(n) if D[k][v] is not None)
        if best is None or m>best: best=m
    return best/30, n
if __name__=="__main__":
    for s in (9,10,11):
        for loc in (False,True):
            r,n=rho(s,loc); print(f"s={s if s<11 else '>=11'} local_cycle_facts={loc}: rho={r} ({float(r):.4f}) states={n}",flush=True)

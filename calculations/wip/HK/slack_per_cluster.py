#!/usr/bin/env python3
"""
Per-cluster effect of the exempt edge e0.   Lemma E asks for a dyadic cycle AVOIDING e0, so a detour through a
cluster only counts if it does not use e0.  With e0 not on f (e0 not in E(f)), e0 can only sit inside the cluster (or
its adjacent 9-/10-face pseudocluster).  For every removable edge e of the cluster graph H we recompute
    Omega(H - e) = extension lengths of detours that avoid e.
Printed: Omega, the worst case over e (smallest Omega'), the lost values, and the drop of max extension.
"""
import sys
from calculations.wip.HK.omega_check import build, parse
from calculations.wip.HK.ilps_gemini import CLUSTER_DATA

def ext(adj, s, t, m, banned=None):
    out=set(); path=[s]; seen={s}
    def dfs(v):
        if v==t: out.add(len(path)-(m+1)); return
        for w in adj[v]:
            if banned and (min(v,w),max(v,w))==banned: continue
            if w not in seen:
                seen.add(w); path.append(w); dfs(w); path.pop(); seen.discard(w)
    dfs(s); return out

def analyse(sizes):
    adj,s,t,Xs=build(sizes); m=len(sizes)
    full=ext(adj,s,t,m)
    fedges={(min(Xs[i],Xs[i+1]),max(Xs[i],Xs[i+1])) for i in range(m)}
    edges={(min(a,b),max(a,b)) for a in adj for b in adj[a]}
    res={}
    for e in sorted(edges-fedges,key=str):
        res[e]=ext(adj,s,t,m,banned=e)
    return full,res

def summarize(label,sizes):
    full,res=analyse(sizes)
    worst=min(res.values(),key=lambda S:(max(S),len(S)))
    lost=sorted(full-worst)
    # edges whose removal changes anything
    ch=sum(1 for S in res.values() if S!=full)
    dM=max(full)-max(worst)
    print(f"{label:16s} Omega={sorted(full)}")
    print(f"{'':16s} edges changing Omega: {ch}/{len(res)};  worst Omega'={sorted(worst)}  lost={lost}  dM={dM}")
    return full,res

if __name__=="__main__":
    todo=[("(3)^3/2 ~ (3,9)",(3,9)),("(3)^7/5 ~ (3,10)",(3,10)),("(3,5)^8/3 ~ (9,3,5)",(9,3,5)),
          ("(3)^4/3 ~ (10,3,10)",(10,3,10)),("(3,5)^7/3 ~ (10,3,5)",(10,3,5)),
          ("(5,3,9,3,5)",(5,3,9,3,5)),("(3,5,6,3)",(3,5,6,3)),("(6,3,6)",(6,3,6)),
          ("(6,3,6,5,3)",(6,3,6,5,3)),("(3,5^3) n/a",None),("(3,5,3)",(3,5,3)),("(5)",(5,)),("(3,6,6,3)",(3,6,6,3))]
    for lab,sz in todo:
        if sz is None: continue
        summarize(lab,sz)

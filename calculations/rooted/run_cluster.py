#!/usr/bin/env python3
"""run_cluster.py - rooted enumeration + leaf scoring for ONE degraded cluster.
  python3 run_cluster.py "6,3,6,5,3" 0.5 [--maxl 2] [--eps2 0] [--r4] [--jobs 8]
args: cluster face sizes (chain adjacent to the large face), eps = degraded excess eps(k) of that large face
      (k=14: 5/3 guessed, k=17: 2/3, k=19: 1/2). Enumeration itself does not depend on k.
Outputs a table per e0 edge (all non-P edges). --r4 re-expands leaves scoring >= 8 (7/9/10-faces only)."""
import os, sys, subprocess, argparse, concurrent.futures as cf
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
TOOLS = os.path.abspath(os.path.join(HERE, "..", "..", "tools"))
sys.path.insert(0, HERE); sys.path.insert(0, TOOLS)
import mkpatch
from score_leaf import parse
import ub_leaf_dp as D
from discord_progress import DiscordProgress
ap=argparse.ArgumentParser(); ap.add_argument("sizes"); ap.add_argument("eps")
ap.add_argument("--maxl",default="2"); ap.add_argument("--eps2",default="0"); ap.add_argument("--r4",action="store_true"); ap.add_argument("--jobs",type=int,default=8)
ap.add_argument("--cap",default="50000000"); ap.add_argument("--std-depth",type=int,default=None,help="faces at depth>=this use non-degraded caps (9:1,10:4/3,11:3/2)"); a=ap.parse_args()
D.STD_DEPTH=a.std_depth
sizes=tuple(int(x) for x in a.sizes.split(",")); eps=Fr(a.eps); eps2=Fr(a.eps2)
BIN=next((p for p in (os.path.join(HERE,"grow_root_fast.exe"),os.path.join(HERE,"grow_root_fast"),os.path.join(HERE,"grow_root.exe"),os.path.join(HERE,"grow_root"),"./grow_root.exe","./grow_root") if os.path.exists(p)), "./grow_root")
SZ="3,5,6,7,9,10,11,12,13"; tag="".join(map(str,sizes)); os.makedirs(f"out_{tag}",exist_ok=True)
cl=mkpatch.cluster(sizes); edges=mkpatch.all_e0(cl)
def run(e):
    p=f"out_{tag}/{e[0]}_{e[1]}"; mkpatch.write_spec(cl,e,p+".spec",3)
    subprocess.run([BIN,p+".spec",a.cap,SZ,a.maxl,p+".leaves","100000"],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,check=True)
    L=parse(p+".leaves") if os.path.exists(p+".leaves") else []
    sc=[(D.analyse(l,epsL=eps,epsL2=eps2)[0],l) for l in L]
    return e,L,sc
print(f"cluster {sizes}  eps={eps}  eps2={eps2}  maxL2={a.maxl}")
print(f"{'e0':<10}{'leaves':>7}{'worst':>8}{'>=8':>5}")
opened={}
worst_all=Fr(0)
with DiscordProgress(f"run_cluster {sizes} (L={a.maxl})", total=len(edges), detail=f"eps={eps}", unit="edges") as dp:
    done_e=0
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs={ex.submit(run,e):e for e in edges}
        for fut in cf.as_completed(futs):
            e,L,sc=fut.result()
            w=max((s for s,_ in sc),default=Fr(0)); bad=[(s,l) for s,l in sc if s>=8]
            worst_all=max(worst_all,w)
            print(f"{str(e):<10}{len(L):>7}{float(w):>8.2f}{len(bad):>5}",flush=True)
            if bad: opened[e]=bad
            done_e+=1
            dp.update(done_e, detail=f"edge {e}: leaves={len(L)} worst={float(w):.2f} (open_edges={len(opened)})")
    dp.finish(f"cluster {sizes}: worst={float(worst_all):.2f}, open_edges={len(opened)}/{len(edges)}", ok=(not opened))
if a.r4 and opened:
    import run_r4_pipeline as P
    for e,bad in opened.items():
        for i,(s0,lf) in enumerate(bad):
            sp=f"out_{tag}/{e[0]}_{e[1]}_r4_{i}.spec"; P.leaf_to_r4_spec(lf,e,sp)
            rem=max(0,int(a.maxl)-P.count_initial_l2(lf)); dump=sp.replace(".spec",".leaves")
            subprocess.run([BIN,sp,a.cap,SZ,str(rem),dump,"100000"],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,check=True)
            ch=parse(dump) if os.path.exists(dump) else []
            w=max((D.analyse(c,epsL=eps,epsL2=eps2)[0] for c in ch),default=Fr(0))
            print(f"  R=4 edge {e} leaf {i}: {float(s0):.2f} -> {len(ch)} children, worst {float(w):.2f}")
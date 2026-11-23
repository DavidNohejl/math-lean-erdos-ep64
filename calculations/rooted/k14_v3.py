"""k=14 v3: paper-form base (types = T14 only, T14' <= 1, no '>=2 active clusters' filter) + at most one degraded (starred) variant,
   with the disjoint-detour sumset pruning of exact_exempt (targets 2,18,50,114) among 'use' clusters.  Reports max eps per star / per base."""
import io, contextlib, sys, json
from fractions import Fraction as Fr
with contextlib.redirect_stdout(io.StringIO()):
    import model_exact2 as M
ilps=M.ilps; X=M.X; K=14
POW={16,32,64,128}; targets=[m-K for m in (16,32,64,128)]; tmask=sum(1<<t for t in targets)
rows=list(ilps.CLUSTER_DATA); T14=ilps.T14; T14P=ilps.T14_PRIME
E={cd[0]:set(X.ext_of(cd)) for cd in rows}; P={cd[0]:cd[1] for cd in rows}; C={cd[0]:Fr(cd[6]) for cd in rows}
SP={cd[0]:bool(cd[2]) for cd in rows}
BETA=X.BETA
def ok_single(n): return not any(K+o in POW for o in E[n])
def run(use_mode, with_T14P=True):
    use={n:(SP[n] or n in BETA) if use_mode=="SP" else True for n in E}
    names=[n for n in E if ok_single(n) and (("*" in n) or n in T14)]
    names.sort(key=lambda n:-float(C[n]/P[n]))
    maxr=[max([Fr(1,3)]+[C[n]/P[n] for n in names[i:]]) for i in range(len(names)+1)]
    thr=K-4; out=[]; cnt=[0]
    def rec(i,rem,tot,chosen,mask,nstar,nT):
        cnt[0]+=1
        if tot+rem*maxr[i]<=thr: return
        if rem==0 or i==len(names):
            T=tot+Fr(rem,3)
            if T>thr: out.append((T,dict(chosen),rem))
            return
        n=names[i]; j=0; m2=mask
        while True:
            if j>0:
                if "*" in n and nstar+j>1: break
                if with_T14P and n in T14P and nT+j>1: break
                if use[n]:
                    s=0
                    for e in E[n]: s|=(m2<<e)
                    m2=s
                    if m2&tmask: break
            if j*P[n]>rem: break
            ch=dict(chosen)
            if j: ch[n]=j
            rec(i+1,rem-j*P[n],tot+j*C[n],ch,m2,nstar+(j if "*" in n else 0),nT+(j if n in T14P else 0))
            j+=1
    rec(0,K,Fr(0),{},1,0,0)
    out.sort(key=lambda t:-t[0]); return out,cnt[0]
if __name__=="__main__":
    for mode in ("SP","ALL"):
        out,c=run(mode)
        print(f"\n=== sumset over {mode} clusters: {len(out)} survivors ({c} nodes)")
        base_eps={}; star_eps={}
        for T,ch,rem in out:
            st=[n for n in ch if "*" in n]
            if not st: print("  NON-DEGRADED SURVIVOR (would contradict HK):",float(T-10),ch); continue
            b=st[0].split("*")[0]; base_eps[b]=max(base_eps.get(b,-9),T-10); star_eps[st[0]]=max(star_eps.get(st[0],-9),T-10)
        for b,e in sorted(base_eps.items(),key=lambda t:-t[1]): print(f"  {b:<22} max eps {e} = {float(e):.4f}")
        json.dump({k:str(v) for k,v in star_eps.items()},open(f"k14_star_eps_{mode}.json","w"))
 
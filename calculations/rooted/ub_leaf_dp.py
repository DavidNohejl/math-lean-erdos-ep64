"""ub_leaf_dp.py - ub_leaf_tight.py with (1) cyclic DP instead of brute force, (2) soundness fixes:
  * no 'fully known' shortcut for faces >=7 (senders / vertices / spokes may still be unreliable)
  * candidate sizes for unknown faces: {3,5,6,7,9,10,11(=any >=11)}   (8,4,16 impossible away from e0)
  * removed the unsound '9+5+6 = 16-cycle' prune (three faces at a vertex give 9+5+6-6 = 14)
  * (3,3)/(5,5) adjacency prunes are skipped when one face contains e0 (depth-0 faces)
Usage: python3 ub_leaf_dp.py "dumps*.txt"   [--eps2 X]"""
import sys, glob
from fractions import Fraction as Fr
from score_leaf import parse, build, G
import ub_leaf
from ub_leaf_tight import max_vg_given_sizes, max_semi_given_sizes, max_adj_given_size
 
NEG=Fr(-10**6)
def cand(s, exempt_f):
    c=[3,5,6,7,9,10,11]
    if s==7 and not exempt_f: c.remove(3)   # 7+3-2 = 8-cycle
    return c
 
def solve(s, raw, ex, kre, vrel, kvg, semi_unrel, ksemi, exempt_f):
    k=len(raw)
    opts=[[raw[i]] if raw[i] is not None else cand(s,exempt_f) for i in range(k)]
    nb_known5=sum(1 for i in range(k) if raw[i]==5)
    any_ex=exempt_f or any(ex)
    def bad(i,a,b):   # adjacent faces across edges i,i+1 (they share a vertex of f and an edge)
        if ex[i] or ex[(i+1)%k]: return False
        if a==3 and b==3: return True
        if a==5 and b==5: return True
        return False
    def edge(i,a,b,c):
        return kre[i] if kre[i] is not None else max_adj_given_size(s,b,a,c)
    def vert(i,a,b):  # vertex i between edge i-1 (face a) and edge i (face b)
        t = kvg[i] if vrel[i] else max_vg_given_sizes(s,a,b)
        if semi_unrel[i]: t+=max_semi_given_sizes(s,a,b)
        return t
    def c5(i,x): return 1 if (x==5 and raw[i] is None) else 0
    best=None
    for x0 in opts[0]:
        for x1 in opts[1]:
            if bad(0,x0,x1): continue
            # state: (x_{i-1},x_i,count5) -> best value
            st={(x0,x1,min(3,c5(0,x0)+c5(1,x1))):vert(1,x0,x1)}
            for i in range(2,k):
                ns={}
                for (a,b,n),v in st.items():
                    for x in opts[i]:
                        if bad(i-1,b,x): continue
                        val=v+edge(i-1,a,b,x)+vert(i,b,x)
                        key=(b,x,min(3,n+c5(i,x)))
                        if ns.get(key,NEG)<val: ns[key]=val
                st=ns
            for (a,b,n),v in st.items():
                if bad(k-1,b,x0): continue
                tot=v+edge(k-1,a,b,x0)+edge(0,b,x0,x1)+vert(0,b,x0)
                if s==7 and not any_ex and nb_known5+n>=3: continue
                if best is None or tot>best: best=tot
    return None if best is None else Fr(4-s)+best+ksemi
 
CAPSTD={9:Fr(1),10:Fr(4,3),11:Fr(3,2)}
EPS_MODE='chain'; EPS_KS=None
STD_DEPTH=None   # if set to d: faces with depth>=d use standard (non-degraded) caps
UNAFF_D3=False   # if True: depth>=3 faces of size 9,10,11 with no depth<=2 neighbor in {3,5,6,9} get cap 0 (HK Lemma 5.6)
def analyse(lf, epsL=Fr(2,3), epsL2=Fr(0), epsL2_d1=None, epsL2_deep=Fr(0)):
    if epsL2_d1 is None: epsL2_d1=epsL2
    rot=build(lf); g=G(rot)
    o=max(range(g.nf), key=lambda f:g.size[f]); g.size[o]=14
    bflag={}
    B=lf['B']
    for t in range(len(B)):
        bflag[frozenset((B[t][0],B[(t+1)%len(B)][0]))]=B[t][1]
    del ub_leaf.LOG[:]; ub_leaf.dis(g,False); S=g.size; LOG=ub_leaf.LOG
    def dsz(a,b):
        h=g.he[(b,a)]
        if h==o: return None if bflag.get(frozenset((a,b)),0)==0 else 14
        return S[h]
    known={}
    for (s,d,c) in lf['faces']:
        f=next(f for f in range(g.nf) if f!=o and set(c)==g.verts[f]); known[f]=(s,d)
    fully={f:all(dsz(a,b) is not None for _,(a,b) in g.across(f)) for f in known}
    def vrel(v):
        if len(g.rot[v])<3: return False
        for w in g.rot[v]:
            if bflag.get(frozenset((v,w)),1)==0: return False
        return True
    out={}; tot=Fr(0); infeasible=False
    for f,(s,d) in known.items():
        if s in (3,5):
            sent=sum(t[3] for t in LOG if t[0]=='f' and t[1]==f)
            vg=sum(t[3] for t in LOG if t[0]=='v' and t[2]==f and vrel(t[1]))
            ub=Fr(4-s)+vg+Fr(1,3)*sum(1 for v in g.faces[f] if not vrel(v))
            if fully[f]: ub-=sent
            ub=min(ub,ub_leaf.CAP[s]); out[f]=(s,d,ub,'rule' if fully[f] else 'cap'); tot+=ub; continue
        if s==6: out[f]=(s,d,Fr(0),'6'); continue
        fv=g.faces[f]; k=len(fv)
        raw=[];ex=[];kre=[];vr=[];kvg=[];su=[];ksemi=Fr(0)
        for i in range(k):
            a,b=fv[i],fv[(i+1)%k]; h=g.he[(b,a)]
            sz=dsz(a,b); raw.append(sz)
            ex.append(h!=o and h in known and known[h][1]==0)
            if h!=o and h in known and fully[h] and S[h] in (3,5):
                kre.append(sum(t[3] for t in LOG if t[0]=='f' and t[1]==h and t[2]==f))
            elif h!=o and S[h] not in (3,5): kre.append(Fr(0))
            elif h==o and sz==14: kre.append(Fr(0))
            else: kre.append(None)
            r=vrel(a); vr.append(r)
            kvg.append(sum(t[3] for t in LOG if t[0]=='v' and t[1]==a and t[2]==f) if r else None)
            sp=[w for w in g.rot[a] if w not in g.verts[f]]; un=False
            if sp:
                w=sp[0]
                if len(g.rot[w])<3 or not vrel(w): un=True
                else:
                    for hw in g.inc[w]:
                        if hw!=o and hw in known and not fully[hw] and S[hw] in (3,5) and hw not in g.inc[a]: un=True
            su.append(un)
        ksemi=sum(t[3] for t in LOG if t[0]=='f' and t[2]==f and t[1] not in g.nbr[f])
        val=solve(s,raw,ex,kre,vr,kvg,su,ksemi,d==0)
        if val is None: infeasible=True; val=Fr(0)     # no consistent boundary: leaf impossible
        if UNAFF_D3 and d >= 3 and s in (9, 10, 11):
            has_d2_cluster_nbr = any(
                h != o and h in known and known[h][1] <= 2 and known[h][0] in (3, 5, 6, 9)
                for h, _ in g.across(f)
            )
            if not has_d2_cluster_nbr:
                out[f] = (s, d, min(Fr(0), val), 'd3_5.6')
                tot += out[f][2]
                continue
        cp=CAPSTD.get(s) if (STD_DEPTH is not None and d>=STD_DEPTH and s in CAPSTD) else ub_leaf.CAP.get(s,Fr(4))
        ub=min(cp,val); out[f]=(s,d,ub,'dp'); tot+=ub
    # eps for extra large faces (L2).
    # - flag 11 (depth 1): L2 touches a depth-0 face (e0 on a chain face) -> eps2.eps_run(S)
    # - flag 12 (depth 2): L2 touches no depth-0 face, so e0 can only lie on a non-chain ear/cap face
    #   (ear_only variants in eps_loc.json, e.g. 5^3 ear or upper 6-face of (6^6_5^6_6)) -> eps2.eps_run_d2(S_ear)
    from l2info import l2_runs, owner_seq
    import eps2
    runs,_=l2_runs(lf)
    # Map each face index in lf['faces'] to the set of sizes of adjacent depth-0 faces
    edge_owners={}
    for fi,(s,d,cyc) in enumerate(lf['faces']):
        for ti in range(len(cyc)):
            edge_owners.setdefault(frozenset((cyc[ti-1],cyc[ti])), []).append((fi,s,d))
    d0_nbr_sz=[set() for _ in range(len(lf['faces']))]
    for owners in edge_owners.values():
        if len(owners)==2:
            (f1,s1,d1),(f2,s2,d2)=owners
            if d2==0: d0_nbr_sz[f1].add(s2)
            if d1==0: d0_nbr_sz[f2].add(s1)
    # Map boundary vertices to preceding/following boundary edge flags along B:
    # at a degree-2 endpoint of an L2 run, if the neighboring boundary edge has flag >= 1
    # (main large face L [1] or another frozen extra large face L2' [>=10]), then by degree-3
    # cubicity that >=14-face directly borders L2 adjacent to the run's end face -> sentinel (14, False).
    mB = len(B)
    b_idx_by_v = {B[ti][0]: ti for ti in range(mB)}
    def _end_large_flags(run):
        seg = run[2]
        v0, v1 = seg[0][0], seg[-1][0]
        if v0 == v1:
            return False, False
        i0 = b_idx_by_v.get(v0)
        i1 = b_idx_by_v.get(v1)
        left_big = (i0 is not None and len(g.rot[v0]) == 2 and B[(i0 - 1) % mB][1] >= 1)
        right_big = (i1 is not None and len(g.rot[v1]) == 2 and B[i1][1] >= 1)
        return left_big, right_big

    e2=Fr(0); epsmax=max(d["epsF"] for d in eps2.DATA if (EPS_KS is None or d["k"] in EPS_KS))
    for r in runs:
        if r[0]==11:
            if EPS_MODE=="chain":
                S=[(o[1],o[2]==0) for o in owner_seq(lf,r) if o]
                lb, rb = _end_large_flags(r)
                if lb: S = [(14, False)] + S
                if rb: S = S + [(14, False)]
                e2+=eps2.eps_run(S, EPS_KS)
            else: e2+=epsL2_d1
        elif r[0]==12:
            if EPS_MODE=="chain":
                S_ear=[(o[1], d0_nbr_sz[o[0]] if o[2]==1 else set()) for o in owner_seq(lf,r) if o]
                lb, rb = _end_large_flags(r)
                if lb: S_ear = [(14, set())] + S_ear
                if rb: S_ear = S_ear + [(14, set())]
                e2+=eps2.eps_run_d2(S_ear, EPS_KS)
            else: e2+=epsL2_deep
        elif r[0]<11: pass
    e2+=(epsmax if EPS_MODE=="chain" else epsL2_d1)*max(0,(lf.get('nL') or len(runs))-len(runs))
    return tot+epsL+e2, out, infeasible
 
if __name__=="__main__":
    e2=Fr(sys.argv[sys.argv.index('--eps2')+1]) if '--eps2' in sys.argv else Fr(0)
    for fn in sorted(glob.glob(sys.argv[1])):
        L=parse(fn); sc=[analyse(l,epsL2=e2)[0] for l in L]
        print(f"{fn:<28} leaves={len(L):<3} worst={float(max(sc)) if sc else 0:<6.2f} >=8:{sum(1 for x in sc if x>=8)}",flush=True)
 
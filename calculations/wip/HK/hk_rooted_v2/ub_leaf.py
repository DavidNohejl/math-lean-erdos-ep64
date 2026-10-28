import os
"""ub_leaf.py - partial-information upper bounds for the zone faces of a rooted-enumeration leaf.
Unknown outside faces (unflagged boundary runs) are bounded by per-size allowances; flagged runs (L, L2) count as size 14."""
import sys, re
from fractions import Fraction as Fr
from calculations.wip.HK.hk_rooted_v2.score_leaf import parse, build, orient, G

_src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'hkrules.py')).read()
_src=_src.replace("    def send(a, b, x):\n        ch[a] -= x; ch[b] += x","    def send(a, b, x):\n        ch[a] -= x; ch[b] += x; LOG.append(('f',a,b,x))")
_src=_src.replace("        def give(face, x): ch[face] += x","        def give(face, x, _v=v): ch[face] += x; LOG.append(('v',_v,face,x))")
_src=_src.replace("    for v in range(g.n):\n        fs = g.inc[v]; ss","    for v in range(g.n):\n        if len(g.rot[v])<3: continue\n        fs = g.inc[v]; ss")
_src=_src.replace("    for f in range(g.nf):\n        if S[f] == 3:","    for f in range(g.nf):\n      try:\n        if S[f] == 3:")
_src=_src.replace("    # ---- vertex rules (12)-(15) ----","      except (IndexError,StopIteration): unc.append(('err',f))\n    # ---- vertex rules (12)-(15) ----")
LOG=[]; _ns={'LOG':LOG}; exec(compile(_src,'hk_log','exec'),_ns); dis=_ns['discharge']

CAP={4:Fr(4,3),5:Fr(2,3),3:Fr(1),6:Fr(0),7:Fr(4),8:Fr(4),9:Fr(7,3),10:Fr(2),11:Fr(2),12:Fr(0),13:Fr(0)}
def adj_max(s):   # max inflow across one edge from an (unknown) adjacent 3-/5-face
    return Fr(0) if s<7 else Fr(1,3) if s<9 else Fr(2,3) if s==9 else Fr(4,3)
def semi_max(s):
    return Fr(0) if s<7 else Fr(2,3) if s<9 else Fr(1) if s<10 else Fr(7,6)
def vg_max(s):
    return Fr(1) if s>=9 else Fr(1,3)

def analyse(lf, epsL=Fr(2,3), epsL2=Fr(0)):
    rot=build(lf); g=G(rot)
    o=max(range(g.nf), key=lambda f:g.size[f]); osz=g.size[o]; g.size[o]=14
    bflag={}
    B=lf['B']
    for t in range(len(B)):
        a=B[t][0]; b=B[(t+1)%len(B)][0]; bflag[frozenset((a,b))]=B[t][1]
    del LOG[:]
    ch,unc=dis(g,False)
    S=g.size
    # size of face across a dart: known face -> size; outer -> 14 if flagged else None
    def across_size(f):
        res=[]
        for h,(a,b) in g.across(f):
            if h==o: res.append(None if bflag.get(frozenset((a,b)),0)==0 else 14)
            else: res.append(S[h])
        return res
    known={}
    for i,(s,d,c) in enumerate(lf['faces']):
        f=next(f for f in range(g.nf) if f!=o and set(c)==g.verts[f]); known[f]=(s,d)
    fully={f:(None not in across_size(f)) for f in known}
    # vertex reliability
    def vrel(v):
        if len(g.rot[v])<3: return False
        for h in g.inc[v]:
            if h==o:
                # which outer edges at v flagged?
                for w in g.rot[v]:
                    if frozenset((v,w)) in bflag and bflag[frozenset((v,w))]==0: return False
        return True
    out={}; tot=Fr(0)
    for f,(s,d) in known.items():
        ac=across_size(f)
        recv=Fr(0); allow=Fr(0)
        if s in (3,5):
            sent=sum(x for t in LOG if t[0]=='f' and t[1]==f for x in [t[3]])
            vg=sum(t[3] for t in LOG if t[0]=='v' and t[2]==f and vrel(t[1]))
            # vertex gifts to a 3/5-face from vertices not reliable: allow 1/3 each
            unrelv=sum(1 for v in g.faces[f] if not vrel(v))
            ub=Fr(4-s)+vg+Fr(1,3)*unrelv
            if fully[f]: ub-=sent      # exact sends only if neighbours' sizes known
            ub=min(ub,CAP[s]); out[f]=(s,d,ub,'rule' if fully[f] else 'cap'); tot+=ub; continue
        if s==6: out[f]=(s,d,Fr(0),'6'); continue
        # s>=7
        for h,(a,b) in g.across(f):
            if h==o:
                if bflag.get(frozenset((a,b)),0)==0: allow+=adj_max(s)
            elif S[h] in (3,5):
                if h in known and fully[h]:
                    recv+=sum(t[3] for t in LOG if t[0]=='f' and t[1]==h and t[2]==f)
                else: allow+=adj_max(s)
        for t in LOG:
            if t[0]=='v' and t[2]==f and vrel(t[1]): recv+=t[3]
        for v in g.faces[f]:
            if not vrel(v): allow+=vg_max(s)
            # semi-adjacent allowance: spoke end unknown or any face around it not fully known
            sp=[w for w in g.rot[v] if w not in g.verts[f]]
            if not sp: continue
            w=sp[0]
            if len(g.rot[w])<3 or not vrel(w): allow+=semi_max(s); continue
            for h in g.inc[w]:
                if h!=o and h in known and not fully[h] and S[h] in (3,5) and h not in g.inc[v]: allow+=semi_max(s)
        # semi-adjacent transfers actually logged
        for t in LOG:
            if t[0]=='f' and t[2]==f and t[1] not in g.nbr[f]: recv+=t[3]
        ub=min(CAP.get(s,Fr(4)), Fr(4-s)+recv+allow)
        out[f]=(s,d,ub,'loc'); tot+=ub
    nL2=len({v[1] for v in lf['B'] if v[1]>=11})  # crude: count distinct L2 depth codes
    nL2=len(set((v[1]) for v in lf['B'] if v[1]>=10))
    return tot+epsL+epsL2*lf.get('nL2',nL2), out

if __name__=="__main__":
    for lf in parse(sys.argv[1]):
        t,out=analyse(lf); print(float(t),[(s,d,str(u),k) for (s,d,u,k) in out.values() if u!=0])

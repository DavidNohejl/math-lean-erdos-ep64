import random, itertools, sys
from fractions import Fraction as Fr

def faces_of(rot):
    n=len(rot)
    succ=lambda v,u: rot[v][(rot[v].index(u)+1)%3]
    fid={}; faces=[]
    for u in range(n):
        for v in rot[u]:
            if (u,v) in fid: continue
            f=[]; a,b=u,v
            while (a,b) not in fid:
                fid[(a,b)]=len(faces); f.append((a,b)); a,b=b,succ(b,a)
            faces.append(f)
    return faces,fid

class G:
    def __init__(s,rot):
        s.rot=rot; s.n=len(rot)
        s.faces,s.fid=faces_of(rot)
        s.size=[len(f) for f in s.faces]
        s.verts=[[a for a,b in f] for f in s.faces]
        s.vset=[set(v) for v in s.verts]
        # neighbours across each edge, in face order
        s.nbr=[[s.fid[(b,a)] for a,b in f] for f in s.faces]
        s.eid={}
        for u in range(s.n):
            for v in rot[u]:
                if u<v: s.eid[(u,v)]=len(s.eid)
        s.fedges=[sum(1<<s.eid[(min(a,b),max(a,b))] for a,b in f) for f in s.faces]
        s.vf=[[s.fid[(v,w)] for w in rot[v]] for v in range(s.n)]
    def semi(s,f,v):
        # face at the outside neighbour w of v (v on f), not containing edge vw
        for w in s.rot[v]:
            if s.fid[(v,w)]!=f and s.fid[(w,v)]!=f:
                continue
        # outside neighbour: the edge at v not on f
        fe=set()
        for a,b in s.faces[f]: fe.add((a,b)); fe.add((b,a))
        w=[w for w in s.rot[v] if (v,w) not in fe][0]
        two={s.fid[(v,w)],s.fid[(w,v)]}
        return [g for g in s.vf[w] if g not in two][0]

def discharge(g):
    sz=g.size; F=len(sz)
    ch=[Fr(4-x) for x in sz]
    vch=[Fr(1)]*g.n
    def send_v(v,f,x): ch[f]+=x
    # --- vertex rules
    for v in range(g.n):
        fs=g.vf[v]; s=[sz[f] for f in fs]
        done=False
        if 3 in s:
            i3=s.index(3); oth=[f for k,f in enumerate(fs) if k!=i3]; so=[sz[f] for f in oth]
            if so[0]>=9 and so[1]>=9:
                for f in oth: ch[f]+=Fr(1,2)
                done=True
            elif sorted(so)[0]==6 and max(so)>=9:
                for f in oth:
                    ch[f]+= Fr(1,3) if sz[f]==6 else Fr(2,3)
                done=True
            elif 5 in so and max(so)>=9:
                f5=[f for f in oth if sz[f]==5][0]; f9=[f for f in oth if sz[f]>=9][0]
                n3=sum(1 for h in g.nbr[f5] if sz[h]==3)
                cond=False
                if n3>=2:
                    cond=True
                    for w in g.rot[v]:
                        if not any(sz[h]==3 for h in g.vf[w]): cond=False
                if cond: ch[f9]+=Fr(2,3); ch[f5]+=Fr(1,3)
                else: ch[f9]+=1
                done=True
        if not done:
            for f in fs: ch[f]+=Fr(1,3)
    # --- face rules
    unc=[]
    for f in range(F):
        a=g.nbr[f]; na=[sz[h] for h in a]
        if sz[f]==3 and len(set(a))==3:
            srt=sorted(na)
            if min(na)>=10:
                t=na.count(10)
                if t!=1:
                    for h in a: ch[h]+=Fr(1,3)
                else:
                    for h in a: ch[h]+= Fr(1,5) if sz[h]==10 else Fr(2,5)
                ch[f]-=1; continue
            if srt[0]==9 and srt[1]>=11:
                for h in a:
                    if sz[h]>=11: ch[h]+=Fr(1,2)
                ch[f]-=1; continue
            if srt[0]==5 and srt[1]>=10:
                f1=[h for h in a if sz[h]==5][0]; o=[h for h in a if h!=f1]
                other3=[h for h in g.nbr[f1] if sz[h]==3 and h!=f]
                if not other3:
                    for h in o: ch[h]+=Fr(1,2)
                else:
                    gg=other3[0]
                    if not (g.vset[o[0]]&g.vset[gg]): ch[o[0]]+=Fr(5,6); ch[o[1]]+=Fr(1,6)
                    elif not (g.vset[o[1]]&g.vset[gg]): ch[o[1]]+=Fr(5,6); ch[o[0]]+=Fr(1,6)
                    else: unc.append((f,'4b')); continue
                ch[f]-=1; continue
            if srt[0]==5 and srt[1]==9 and srt[2]>=11:
                f1=[h for h in a if sz[h]==5][0]; f2=[h for h in a if sz[h]==9][0]; f3=[h for h in a if sz[h]>=11][0]
                ex=[h for h in g.nbr[f1] if sz[h]==3 and h!=f and f2 in g.nbr[h]]
                if ex: ch[f3]+=1
                else: ch[f2]+=Fr(1,6); ch[f3]+=Fr(5,6)
                ch[f]-=1; continue
            if srt[0]==6 and srt[1]>=9 and srt[2]>=9:
                if srt[1]==9 and srt[2]>=11:
                    for h in a:
                        if sz[h]==9: ch[h]+=Fr(1,6)
                        elif sz[h]>=11: ch[h]+=Fr(5,6)
                    ch[f]-=1; continue
                if srt[1]>=10:
                    for h in a:
                        if sz[h]>=10: ch[h]+=Fr(1,2)
                    ch[f]-=1; continue
                unc.append((f,'6x')); continue
            if srt[0]==6 and srt[1]==6 and srt[2]>=9:
                f1=[h for h in a if sz[h]>=9][0]
                if srt[2]>=10: ch[f1]+=Fr(4,3); ch[f]-=Fr(4,3)
                else:
                    ch[f1]+=Fr(2,3); ch[f]-=Fr(2,3)
                    # (3,6,6)-vertex
                    for v in g.verts[f]:
                        if sorted(sz[h] for h in g.vf[v])==[3,6,6]:
                            gg=g.semi(f,v)
                            if sz[gg]>=7: ch[gg]+=Fr(2,3); ch[f]-=Fr(2,3)
                continue
            if srt==[6,6,6]:
                for v in g.verts[f]:
                    gg=g.semi(f,v)
                    if sz[gg]>=9: ch[gg]+=1; ch[f]-=1
                continue
        if sz[f]==5:
            n3=sum(1 for h in a if sz[h]==3)
            big=[h for h in a if sz[h]>=7]
            if n3==0 and len(big)>=2:
                for h in big: ch[h]+=Fr(1,3); ch[f]-=Fr(1,3)
            elif sorted(na)==[6,6,6,6]+[max(na)] and max(na)>=10 and na.count(6)==4:
                h=[h for h in a if sz[h]>=10][0]; ch[h]+=Fr(2,3); ch[f]-=Fr(2,3)
            elif na.count(6)==5:
                for v in g.verts[f]:
                    gg=g.semi(f,v)
                    if sz[gg]>=10: ch[gg]+=Fr(1,6); ch[f]-=Fr(1,6)
    return ch,unc

K4=[[1,2,3],[0,3,2],[0,1,3],[0,2,1]]
def grow(rot,rng,bias):
    rot=[list(r) for r in rot]; g=G(rot)
    f=rng.choices(range(len(g.faces)),weights=[x**bias for x in g.size])[0]
    fd=g.faces[f]; m=len(fd)
    i,j=rng.sample(range(m),2)
    if i>j:i,j=j,i
    (a1,b1),(c1,d1)=fd[i],fd[j]
    n=len(rot); q=rot+[[0,0,0],[0,0,0]]; x,y=n,n+1
    def repl(v,fr,to): q[v][q[v].index(fr)]=to
    repl(a1,b1,x); repl(b1,a1,x); repl(c1,d1,y); repl(d1,c1,y)
    q[x]=[a1,y,b1]; q[y]=[c1,x,d1]
    return q

def consistent(g,fa,fb,ball,limit=14):
    """True if no guard-valid dyadic cycle as boundary of a face subset of ball."""
    ball=list(ball)
    if len(ball)>limit: return None
    DY={4,8,16,32,64,128}
    k=len(ball)
    masks=[g.fedges[f] for f in ball]
    ia=ball.index(fa); ib=ball.index(fb)
    cur=[0]*(1<<k)
    for U in range(1,1<<k):
        low=(U&-U).bit_length()-1
        cur[U]=cur[U&(U-1)]^masks[low]
        c=bin(cur[U]).count('1')
        if c in DY:
            if ((U>>ia)&1)!=((U>>ib)&1): continue
            # single cycle?
            if is_cycle(g,cur[U]): return False
    return True

def is_cycle(g,mask):
    inv={v:k for k,v in g.eid.items()}
    adj={}
    m=mask
    while m:
        b=m&-m; e=b.bit_length()-1; m^=b
        u,v=inv[e]; adj.setdefault(u,[]).append(v); adj.setdefault(v,[]).append(u)
    if any(len(x)!=2 for x in adj.values()): return False
    s=next(iter(adj)); seen={s}; st=[s]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    return len(seen)==len(adj)

def ball_faces(g,seeds,r):
    seen=set(seeds); fr=set(seeds)
    for _ in range(r):
        nf=set()
        for f in fr:
            for h in g.nbr[f]:
                if h not in seen: nf.add(h)
        seen|=nf; fr=nf
    return seen

if __name__=="__main__":
    # conservation test
    rng=random.Random(1)
    rot=K4
    for t in range(40):
        rot=grow(rot,rng,1.0)
    g=G(rot); ch,unc=discharge(g)
    # total: faces + vertices(ch sent) -> faces ch sum should be 8 - sum(vertex remaining)=8 since vertices end 0
    print("n",g.n,"sum ch*",sum(ch),"uncovered",unc[:3])

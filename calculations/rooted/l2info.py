"""
l2info.py - ???
"""

from collections import Counter
def runs(lf):
    deg=Counter()
    for a,b in lf['edges']: deg[a]+=1; deg[b]+=1
    B=lf['B']; m=len(B); opens=[i for i in range(m) if deg[B[i][0]]==2]
    out=[]
    if not opens: return [(B[0][1],m,B+[B[0]])]
    for k in range(len(opens)):
        i=opens[k]; j=opens[(k+1)%len(opens)]; l=(j-i)%m or m
        seg=[B[(i+t)%m] for t in range(l+1)]   # l edges, l+1 vertices (last = next open vertex)
        out.append((seg[0][1],l,seg))
    return out
def l2_runs(lf):
    r=runs(lf); bad=[x for x in r if len({e[1] for e in x[2][:-1]})>1]
    return [x for x in r if x[0]>=10], bad
 
def owner_seq(lf, run):
    """faces (size, depth) adjacent along a flagged run, in order, merged consecutive duplicates"""
    own={}
    for fi,(s,d,cyc) in enumerate(lf['faces']):
        for i in range(len(cyc)): own[frozenset((cyc[i-1],cyc[i]))]=(fi,s,d)
    seg=run[2]; seq=[]
    for t in range(len(seg)-1):
        a=seg[t][0]; b=seg[t+1][0]; o=own.get(frozenset((a,b)))
        if o is None: seq.append(None); continue
        if not seq or seq[-1]!=o: seq.append(o)
    return seq
 
"""eps2.py - degraded excess eps for (a) the main large face L given the position of e0 in its cluster, (b) an extra large
face L2 given the chain of faces adjacent to it in the leaf. Data: eps_loc.json (model Omega, see eps_table.py / eps_loc.py).
Every entry: k, cluster sizes along f, variant name, eps (max over exact survivors), locs = face-index tuples where e0 can sit."""
import json, os
from fractions import Fraction as Fr
DATA=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "eps_loc.json")))
for d in DATA: d["epsF"]=Fr(d["eps"]).limit_denominator(60)
KS=sorted({d["k"] for d in DATA})
 
def eps_main(k, sizes, e0_faces):
    """e0 lies on cluster faces e0_faces (tuple of indices into `sizes`, empty if on none)."""
    best=Fr(0); t=tuple(sorted(e0_faces))
    for d in DATA:
        if d["k"]==k and tuple(d["sizes"])==tuple(sizes):
            if list(t) in d["locs"]: best=max(best,d["epsF"])
        # reversed chain
        if d["k"]==k and tuple(d["sizes"])==tuple(sizes[::-1]) and tuple(sizes)!=tuple(sizes[::-1]):
            n=len(sizes); tr=tuple(sorted(n-1-i for i in t))
            if list(tr) in d["locs"]: best=max(best,d["epsF"])
    return best
 
def _compat_regular(S, d):
    """S = list of (size, has_e0) along the run. True if chain S can contain an e0 face of variant d."""
    T=d["sizes"]; n=len(T); r=len(S)
    for L in d["locs"]:
        for seq in (S, S[::-1]):
            for w in range(-r, n+1):
                ok=True; E=set()
                for j,(s,e) in enumerate(seq):
                    idx=w+j
                    if 0<=idx<n:
                        if T[idx]!=s: ok=False; break
                    if e: E.add(idx)
                if not ok or not E: continue
                if not E <= set(L): continue
                # every face of L that falls on the visible window must be an e0 face of S
                if any((0<=i-w<r) and not seq[i-w][1] for i in L): continue
                if not _merged_ok(seq, T, w): continue
                return True
    return False
 
def _merged_ok(seq, T, w):
    """Combine the real chain `seq` with the cluster window T (placed at offset w); reject if the merged face sequence violates
    Corollary 2.3 (no adjacent 3-3, 5-5, 9-9; a 6-face is adjacent to at most one 3-face)."""
    n=len(T); r=len(seq); lo=min(0,w); hi=max(n,w+r)
    M=[]
    for idx in range(lo,hi):
        if 0<=idx<n: M.append(T[idx])
        elif 0<=idx-w<r: M.append(seq[idx-w][0])
        else: M.append(None)
    for a,b in zip(M,M[1:]):
        if a is not None and a==b and a in (3,5,9): return False
    for a,b,c in zip(M,M[1:],M[2:]):
        if a==3 and b==6 and c==3: return False
    return True
 
def _compat_pseudo(S, d):
    base=d["base"]; has3=any(s==3 and e for s,e in S); has35=any(s in (3,5) and e for s,e in S)
    return has3 if base.startswith("(3)^") else has35
 
def eps_run(S, ks=None):
    """S: list of (size, has_e0). Returns max eps over compatible degraded variants (0 if none)."""
    best=Fr(0)
    for d in DATA:
        if ks and d["k"] not in ks: continue
        if d["pseudo"]:
            if _compat_pseudo(S,d): best=max(best,d["epsF"])
        elif _compat_regular(S,d): best=max(best,d["epsF"])
    return best
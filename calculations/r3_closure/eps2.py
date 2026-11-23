import json
from fractions import Fraction as Fr
DATA=json.load(open("eps_loc.json"))
for d in DATA: d["epsF"]=Fr(d["eps"]).limit_denominator(60)
def _compat_regular(S, d):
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
                if any((0<=i-w<r) and not seq[i-w][1] for i in L): continue
                if not _merged_ok(seq, T, w): continue
                return True
    return False
def _merged_ok(seq, T, w):
    n=len(T); r=len(seq); lo=min(0,w); hi=max(n,w+r); M=[]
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
    best=Fr(0)
    for d in DATA:
        if ks and d["k"] not in ks: continue
        if d["pseudo"]:
            if _compat_pseudo(S,d): best=max(best,d["epsF"])
        elif _compat_regular(S,d): best=max(best,d["epsF"])
    return best

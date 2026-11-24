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
    """S = list of (size, has_e0) along the run (with (14, False) sentinels at ends bordering another >=14 face).
    True if chain S can contain the e0 face(s) of variant d.
    Every L in eps_loc.json has len(L) <= 2 and span <= 2 (if span==2, mid face is a depth-1 3-face),
    so in any R >= 2 complete leaf all faces of L (and any intervening 3-face) are fully expanded and
    must appear together on the same run: hence E == set(L)."""
    T=d["sizes"]; n=len(T); r=len(S)
    for L in d["locs"]:
        Lset=set(L)
        for seq in (S, S[::-1]):
            for w in range(-r, n+1):
                ok=True; E=set()
                for j,(s,e) in enumerate(seq):
                    idx=w+j
                    if 0<=idx<n:
                        if T[idx]!=s: ok=False; break
                    if e: E.add(idx)
                if not ok or E!=Lset: continue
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

def _compat_ear(S_ear, d):
    """S_ear: list of (size, d0_nbr_sizes_set) for faces along a depth-2 L2 run (flag 12).
    True if a depth-1 face along the run touches a depth-0 non-chain ear/cap face (3-face for 5^3,
    or 6-face for (6^6_5^6_6)) and the visible face sequence is compatible with d['sizes']."""
    if not d.get("ear_only"): return False
    T=d["sizes"]; n=len(T); r=len(S_ear); base=d["base"]
    if base=="(6^6_5^6_6)":
        need_d0=6
        valid_pos={0,1,2}
    else:
        need_d0=3
        # 5^3 ear sits on a 5-face in T (pos 1 in (3,5^3); pos 4 in (5,3,9,3,5^3); pos 0 or 4 in (5^3,3,9,3,5^3))
        if base=="(5,3,9,3,5^3)": valid_pos={4}
        else: valid_pos={i for i,s in enumerate(T) if s==5}
    for seq in (S_ear, S_ear[::-1]):
        plain=[(s, False) for s,_ in seq]
        for w in range(-r, n+1):
            ok=True; hit=False
            for j,(s,d0s) in enumerate(seq):
                idx=w+j
                if 0<=idx<n:
                    if T[idx]!=s: ok=False; break
                    if idx in valid_pos and need_d0 in d0s: hit=True
            if ok and hit and _merged_ok(plain, T, w):
                return True
    return False

def eps_run_d2(S_ear, ks=None):
    """Max degraded eps for a depth-2 L2 run (flag 12) whose e0 can only lie on a non-chain ear/cap face."""
    best=Fr(0)
    for d in DATA:
        if ks and d["k"] not in ks: continue
        if _compat_ear(S_ear, d): best=max(best, d["epsF"])
    return best
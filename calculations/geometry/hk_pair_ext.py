"""Pseudo-vs-ORDINARY 'consecutive' pair types for hk_exact.max_total (item 2, consecutive case only).
 
Needs ONE hook in hk_exact.max_total:  new kwarg  extra_types=None  and, after build_types(...):
    if extra_types: types += extra_types(k, use_F)
Result 2026-10-29 (k=17..30, extra=[] i.e. no lit.py sub-cases): max total(f) <= k-4 everywhere; only k=21 moves (15.33 -> 15.5, target 17).
 
Pair omega = chain_omega(merged chain) | Omega_X(Lemma 4.1) | chain_omega(pseudo chain): each member is achievable alone, so this
under-approximates the true reachable set and can only RAISE the max (sound direction).
NOT modelled: types with 5^3 / underlined superscripts, (3)^4/3, non-consecutive touching (see notes in chat).
"""
import os, re, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
sys.path.insert(0, os.path.abspath(os.path.join(_HERE, "..", "ilp")))
import hk_exact as H
import ilps
 
def chain_of(name):
    m = re.fullmatch(r"\(([\d,]+)\)", name)
    return [int(x) for x in m.group(1).split(",")] if m else None
 
def make_extra(k, use_F):
    data = {c[0]: c for c in ilps.CLUSTER_DATA}
    out = []
    for y, (cy, gy) in H.PSEUDO_CHAINS.items():
        for xname, cd in data.items():
            if xname in H.PSEUDO_CHAINS or xname == "(3)^4/3":
                continue
            if not (cd[3] if use_F else cd[2]):
                continue
            cx = chain_of(xname)
            if cx is None:
                continue
            for tag, merged in (("L", cy + cx), ("R", cy + cx[::-1])):
                om = H.chain_omega(merged) | set(cd[5]) | H.chain_omega(cy)
                out.append(H.Type(f"[{y}>{xname}{tag}]", data[y][1] + cd[1], data[y][6] + cd[6], True, om,
                                  {y: 1, xname: 1} if y != xname else {y: 2}))
    return out
 
if __name__ == "__main__":
    for k in range(17, 31):
        if k in (16, 32):
            continue
        use_F = k in (17, 18)
        b, _ = H.max_total(k, [], use_F)
        e, ew = H.max_total(k, [], use_F, extra_types=make_extra)
        print(k, k - 4, float(b), float(e), ew if e != b else "")
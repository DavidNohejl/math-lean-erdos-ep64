"""c0_unit.py - lemma-free density bound rho_F(s) for the charge entering a face f of size s.
Unit i = vertex x_i + edge x_i x_{i+1}.  Depends only on the sizes (p,q,r) of the faces across edges i-1,i,i+1 of f.
  u(p,q,r) = vg(s;p,q) + semi(s;p,q) + adj(s;q;p,r)       (hkrules.py, Rules 1-15; same maxima as ub_leaf_tight.py)
Only structural constraint used: no two adjacent 3-faces (3-connectivity).  No cycle facts, so e0-free.
Size classes: 3,5,6,7(=other, sends nothing),9,10,11(=any >=11).
rho_F(s) = max cycle mean of the graph on states (p,q), edge (p,q)->(q,r) with weight u(p,q,r).
Then ch*(f) <= 4 - k + rho_F * k for every closed boundary of length k."""
from fractions import Fraction as Fr
import itertools, sys

def vg(s, h1, h2):
    if s < 9: return Fr(1,3)
    if 3 not in (h1,h2): return Fr(1,3)
    other = h2 if h1==3 else h1
    if other==5: return Fr(1)
    if other==6: return Fr(2,3)
    if other>=9: return Fr(1,2)
    return Fr(1,3)
def semi(s, h1, h2):
    if s < 7: return Fr(0)
    if h1==6 and h2==6: return Fr(2,3) if s<9 else Fr(1)
    return Fr(0)
def adj(s, h, hp, hn):
    if h==3:
        if s<9: return Fr(0)
        a,b = sorted((hp,hn))
        if s==9:
            if a==5 and b>=11: return Fr(1,6)
            if a==6 and b>=11: return Fr(1,6)
            if a==6 and b==6: return Fr(2,3)
            return Fr(0)
        if s==10:
            if a==10 and b>=10: return Fr(1,3)
            if a>=11 and b>=11: return Fr(1,5)
            if a==5 and b>=10: return Fr(5,6)
            if a==6 and b>=10: return Fr(1,2)
            if a==6 and b==6: return Fr(4,3)
            return Fr(0)
        if a>=11 and b>=11: return Fr(1,3)
        if a==10 and b>=10: return Fr(2,5) if b>=11 else Fr(1,3)
        if a==9 and b>=11: return Fr(1,2)
        if a==5 and b>=10: return Fr(5,6)
        if a==5 and b==9: return Fr(1)
        if a==6 and b==9: return Fr(5,6)
        if a==6 and b>=10: return Fr(1,2)
        if a==6 and b==6: return Fr(4,3)
        return Fr(0)
    if h==5:
        if s<7: return Fr(0)
        if hp==3 or hn==3: return Fr(0)
        if s>=10 and hp==6 and hn==6: return Fr(2,3)
        return Fr(1,3)
    return Fr(0)

C = [3, 5, 6, 7, 9, 10, 11]
def u(s, p, q, r):
    return vg(s, p, q) + semi(s, p, q) + adj(s, q, p, r)

def rho(s):
    S = [(p, q) for p in C for q in C if not (p == 3 and q == 3)]
    idx = {x: i for i, x in enumerate(S)}
    E = []
    for (p, q) in S:
        for r in C:
            if q == 3 and r == 3: continue
            E.append((idx[(p, q)], idx[(q, r)], u(s, p, q, r), (p, q, r)))
    n = len(S)
    # Karp max cycle mean
    NEG = None
    D = [[NEG] * n for _ in range(n + 1)]
    for v in range(n): D[0][v] = Fr(0)
    for k in range(1, n + 1):
        for (a, b, w, _) in E:
            if D[k - 1][a] is not None and (D[k][b] is None or D[k - 1][a] + w > D[k][b]):
                D[k][b] = D[k - 1][a] + w
    best = None
    for v in range(n):
        if D[n][v] is None: continue
        m = None
        for k in range(n):
            if D[k][v] is None: continue
            val = (D[n][v] - D[k][v]) / (n - k)
            if m is None or val < m: m = val
        if m is not None and (best is None or m > best): best = m
    umax = max(E, key=lambda e: e[2])
    return best, umax

if __name__ == "__main__":
    for s in (9, 10, 11):
        b, um = rho(s)
        print(f"s={s if s<11 else '>=11'}: rho_F={b} = {float(b):.4f}   max single unit u={um[2]} at (p,q,r)={um[3]}")

# Which faces can e0 affect? (cluster/lemma-defined "audit zone" for Lemma E)
 
Status: derived by reading HK (EJC 2013) Sections 2-5; NOT machine-checked. Items marked (?) are the ones I could not trace to the end.
 
## Principle
HK prove ch*(f) <= 0 for every face f from the hypothesis "G has no 2^m-cycle". For Lemma E the hypothesis is "G - e0 has no 2^m-cycle".
A proof of ch*(f) <= 0 survives unchanged if every cycle it uses avoids e0. Each such proof builds its cycles inside a union U(f) of faces.
Since e0 lies on exactly two faces (fa, fb), the proof for f is *unaffected* unless fa or fb belongs to U(f) (as a face whose boundary is used).

So: f is possibly affected  <=>  some face of U(f) is fa or fb.

(A face of size > 32 is never a helper in a Section 2/3 lemma, because those
only forbid cycles of length 4, 8, 16, 32 -- a helper face's boundary has to fit inside such a cycle.)
Faces that contain e0 (fa, fb) are affected by definition: the ILPs assume e0 not in E(f), which is why fa, fb >= 6 are handled by initial charge.
 
## Radius table: U(f) lies within dual distance rho(f) of f


|     f    | proofs used | helper faces | rho | confidence |
|----------|-------------|--------------|-----|------------|
| 4, 8, 16 | such a face is itself a 2^m-cycle | only possible if it contains e0 (seed) | seed | high |
| 3 | 5.2 with 2.2-2.11, 2.3, Rules 1-8,12-14 | f_i (dist 1); g_i and f* touching S (dist 2); Rule 4(b)/5(b) g adjacent to f_1 (dist 2) | 2 | medium |
| 5 | 5.2 with 2.12-2.15, Rules 9-11, 14 | f_i, y-faces, semi-adjacent g_j (dist 2) | 2 | medium |
| 6 | 5.2: receives only vertex gifts of 1/3 (Rule 13/15), never face transfers; ch* = -2 + 6/3 = 0 for every configuration | none | 0 (never affected) | high (checked with hkrules.py: 6-faces always end at 0) |
| 7 | 5.2 Case 1 uses the 3-face of a (6_3_6) cluster semi-adjacent to f and Lemma 2.11 around it; Case 2 uses 2.14 around a 5-face | up to dist 3 | 3 | medium (?) |
| 9-15 | 5.6 hand proofs: Pi_f clusters (Lemma 3.4-3.14), extension Omega (Lemma 4.1) | cluster faces dist 1-2; faces meeting a cluster (3.9-3.11, uses 2.8, 2.9, 2.11) dist 2-3 | 3 | medium (?) |
| 17-71 | ILPs: same clusters, Lemma 5.8, 2.10 for k = 17,18 | f', f'' adjacent to g_i: dist 3 | 3 | medium (?) |
| >= 72 | 5.5: pure counting, no cycles | none | 0 (never affected) | high |
 
Consequences
1. Zone Z = { f : d(f, {fa,fb}) <= rho(f) } with rho = 2 for |f| in {3,5}, 3 for |f| >= 7, 0 for 6 and >= 72.  So R = 3 suffices *if* the table is right;
   R = 2 would not (faces of size >= 7 at distance 3 can be affected).
2. A face of size >= 34 contributes no helper cycles, so "big seed face => neighbours unaffected" holds except for the neighbours' own use of fa/fb as THE face f
   (they are not f). Hence if fa (or fb) has size >= 34 its dual neighbours are not in Z through fa, and Z stays finite. For 10 <= |fa| <= 33 the
   neighbours of fa at distance 1 can be in Z (lemma helper), and there may be up to 33 of them. (?)
3. Faces of size 3, 5 at distance 3 from {fa,fb}, and 6-faces anywhere, are NOT in Z: ch* <= 0 there. The zone sum may drop them.
4. Large faces f >= 14 in Z: only through (i) e0 inside a cluster of f (cluster faces are adjacent or semi-adjacent to f, so d(f,{fa,fb}) <= 3) -> degraded ILP, excess eps(k);
   (ii) f in {fa,fb} -> seeds. Degraded excess so far: eps(12)=eps(13)=0 (closed), eps(14) = 1.33 (guessed rule), eps(17)=2/3, eps(19)=1/2, others 0.
5. The charge of f in Z that is not in the patch interior is bounded by the ILP value (large f) or by the per-size maxima: 3-face <= 1, 5-face <= 2/3,
   4-face <= 4/3 (seed only), 6-face = 0; faces 7..13 are the ones for which only the enumerated neighbourhood bounds the charge.
## What grow_face (R=3, sizes <= 13) covers, and what it does not
- It places all faces at dual depth <= 3 with sizes in {3,5,6,7,9,...,13}: this IS Z for rho = 3, but only when every face of Z has size <= 13.
- Zero witnesses (as in wip.tex table) means: every Z whose faces all have size <= 13 contains a dyadic cycle avoiding e0 (modulo open cap-hit prefixes).
- Remaining case: Z contains a face of size >= 14 (not seed). By item 4 such a face is "affected" only if e0 is in one of its clusters, i.e. the cluster structure of that face
  is a degraded one from the ILP. This case is not enumerated by grow_face and is handled only by eps(k) -- but eps(k) bounds ch*(f) for that single face, not the other
  faces of Z. A rigorous closure needs: charge(Z) <= sum over zone faces with explicit neighbourhood + eps(k) < 8, i.e. the ball sum with a wildcard large face.
  Measurement: a serial re-implementation of grow_face runs at ~1e4 nodes/s; R=1 with sizes <= 13 already has > 4.7e3 complete balls in the first 1e5 nodes,
  so adding sizes >= 14 at R=3 is out of reach for that approach.
 
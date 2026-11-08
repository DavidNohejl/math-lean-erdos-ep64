# Edge-level audit: HK 3.11 (1.i) and 3.13(i)
 
Center face = f (the big face whose ch*(f) <= 0 is being proved via Pi_f). dist = dual distance from f.
Tags: [STRUCT] no cycle used (definitions, Pi_f maximality, cubic geometry), e0-free.
      [3CONN] uses only 3-connectivity/planarity (2.1, 2-cuts), e0-free.
      [B] boundary cycle of a dual-connected union of faces (Lemma 2.2(1)/(2)), certificate set W = the union's faces.
      [U] cycle found somewhere inside the union graph of a face set W.
      [UNWRITTEN] the paper gives no proof text; radius is a bound on what any such proof can use.
 
## 0. Sharper certificate rule (refines section 1 of radius_argument.md)
 
Let W be a set of faces whose union is the subgraph U(W) (all edges lying on a face of W).
e0 lies on exactly two faces, fa and fb.
 
* Type [B]: C = boundary of the union of a dual-connected W. Because G is cubic and 3-connected, two faces that share a vertex share an
  edge, and two faces share at most one edge (1.3). So when W induces a tree (or the three faces at a vertex) the boundary is a simple
  cycle of length sum|f_i| - 2(|W|-1) (resp. p+q+r-6), and an edge lies on C iff exactly ONE of its two faces is in W.
  Hence  e0 in C  iff  exactly one of {fa, fb} is in W.
  So a [B] certificate is invalidated only if W contains exactly one of fa, fb. If it contains both, or neither, it stays valid.
* Type [U]: e0 is an edge of U(W) iff fa or fb is in W. Conservative rule: invalid only if fa or fb is in W.
* Chords. An edge pu produced by 2.1 / planarity ("p u in E(G)") that does NOT lie on a face of W has its two faces in the closed
  1-neighbourhood of W. It can be e0 only if fa, fb are those two faces. Radius is then radius(W) + 1.
  A forced edge that lies on a W-face (a path inside a face, as in 2.5(2) and 2.10) costs nothing.
* Instance vs statement. A lemma stated for all f* has certificates that reach far when f* is far. The audit counts only the instances
  actually invoked in the proof being audited.
## 1. Geometry used (distances from f)
 
Cluster c1 of type (6,3,6) with 6-faces f1,f2 on f (edges x1x2, x2x3), shared spoke x2y2:
* f3 = the 3-face at y2 (the "underlined 3"), semi-adjacent to f through x2y2. dist 2.
* f4 = the upper face over u1u2 (6-face for (6^3 6)), adjacent to f1,f2,f3. dist 2.
* f1 = x1 x2 y2 u1 p y1. The far edge x1y1 of f1 is the edge shared with the chain neighbour g of f at x1. So g = h_1 of Lemma 2.5(2).
* Semi-adjacent faces of f3 (2.1 notation): f itself (via x2y2), the face h' at p, and the face h'' at the matching vertex on f2's side.
  h', h'' are adjacent to f1, f2 resp., so dist 2.
* The 3-face f3 has all its neighbours 6-faces here (f1,f2,f4), so the section 2.1.1 lemmas 2.4-2.10 apply with "f" := f3 and S := f1+f2+f4.
  f3 is at dist 2 from f, but S and the semi-adjacent faces of f3 are all within dist 2 of f except faces beyond the far edge of f4.
Cluster types of T1 (3.11 case 1): all faces are chain faces (dist 1) except the "superscript 3" (ear) of a 5^3, glued on a roof edge of a
chain 5-face (dist 2). Both endpoints of the ear's shared edge, and the ear's third vertex's two outer faces, lie on or next to that 5-face.
 
## 2. Lemma 3.13(i), step by step
 
Text note: the statement reads t(c1) = (6^{\underline 6} 6). From the proof (Chain(c1) = {f1,f2}, |f3| = 3, and (ii) excluding the same type)
it must be (6^{\underline 3} 6). I read it that way.
 
| step in proof | tool | certificate faces W (dist) | tag | max dist |
|---|---|---|---|---|
| reduce to V(P(c1)) ∩ V(P(c2)) = ∅ "as in 2.10 and 2.9" | 2.9/2.10 around the 3-face f3: S∪f3 plus f',f'' in c2 touching Chain(c1) | f3 2, f1 1, f2 1, f4 2, f (=g_i) 0, f' and f'' in F(c2) touching f1/f2: <= 2 | [U] [UNWRITTEN] | 2 |
| g in Chain(c2), g ∉ F(c1), g touches P(c1) | Pi_f definition, 3.12 inspection | – | [STRUCT] | 1 |
| g consecutive to Chain(c1) "by 2.3(0)" | faces at x1 are f, f1, g (cubic) | – (the claim is forced by cubic geometry) | [STRUCT] | 1 |
| |g| ≠ 3 | 2.3(3): 6-face f1 with two 3-face neighbours g, f3 gives a tree of sum 12 = 2·2+8, an 8-cycle | {f1, g, f3} = 1,1,2 | [B] | 2 |
| |g| ≠ 5 | 2.5 shows g meets c1 only in the f1-edge, then c' = g∪c1 is a cluster of type (5,6^3 6), contradicting maximality of Pi_f | S(f3), f3, g | [3CONN]+[STRUCT] | 2 |
| |g| = 6, g1 ∈ F(c2) a 3-face adjacent to g | inspection of S_all | – | [STRUCT] | – |
| g1 adjacent to f: c' = g∪g1∪c1 is a (3,6,6^3 6) cluster | 2.5, 2.3(3) (6-face g adjacent to two 3-faces is excluded) | g 1, g1 1, f1 1, f3 2 | [B]+[STRUCT] | 2 |
| g1 not adjacent to f: g2 ∈ F(c2) a 6-face adjacent to f, g, g1; g2 ≠ f1 by 2.3(3) | inspection, 2.3(3) tree {g2, g1, f3-or-g?} | g2 1, g1 2, g 1 | [B] | 2 |
| final: f1∪f2∪f3∪g∪g1∪g2 contains a 4-, 8- or 16-cycle | 2.5, 1.3, planarity | f1 1, f2 1, f3 2, g 1, g1 2, g2 1 | [U] | 2 |
 
Result for 3.13(i): every certificate set W has dist <= 2. The "same arguments as 2.9 and 2.10" line is the only step without text, and it
is a [U] certificate around f3, so its faces are S(f3) (dist <= 2), the semi-adjacent faces of f3 (dist <= 2) and the two touching faces of c2
(dist <= 2 by construction). So rho(3.13(i)) = 2, conditional on that unwritten line.
 
## 3. Lemma 3.11 (1.i)
 
Statement: for t(c1) in T1 = {(9,3,5,3), (3,9,3,5,3), (3,9,5^3,3), (9,3,5^3), (3,9,3,5^3), (5^3,3,9,3,5^3), (5^3,3,9,5,9,3,5^3)},
c1 is disjoint from every f' in F(G)\F(c1) with |f'| in {5,6,9}. Paper's proof: "by 2.2(1), 2.3 and the definition of Pi_f it can be easily verified".
[UNWRITTEN]. Text omission: f' = f must be excluded (f can itself be a 9-face and meets c1 along P(c1)).
 
### 3a. Where f' can be (this part is proved, not assumed)
Let v be in V(f') ∩ V(c1), f' ≠ f, f' not in F(c1). v lies on a face g of F(c1). In a cubic graph the three faces at v are pairwise adjacent.
* g a chain face (dist 1): f' is adjacent to g, so dist(f') <= 2. The third face at v is adjacent to g and to f', so it is also <= 2.
* g an ear 3-face (dist 2): two of its vertices (b, c) lie on the chain 5-face r it is glued to. Faces at b or c are r, the ear, and one more face
  adjacent to r. The ear's third vertex w has faces ear, A, B, where A is across edge cw (A contains c, so A is adjacent to r) and B across wb (B contains b,
  so B is adjacent to r). So f' ∈ {faces adjacent to r} and dist(f') <= 2.
So every f' touching c1 is within dist 2 of f, and every face at a touching vertex is within dist 2. (The earlier note's "up to 3" came from adding 1 to the
ear's distance and forgetting that the ear's vertices sit on the chain 5-face.)
### 3b. What the proof can use
* A [B] tree W must be dual-connected and contain f' and faces of c1. Since f' touches c1 it is adjacent to a face of F(c1), so W ⊆ F(c1) ∪ {f'}: dist <= 2.
* 2.3(1)-(6) and 2.2(2) instances act on the faces at the touching vertex/edge: dist <= 2 by 3a.
* The definition of Pi_f (maximality, F(c) not contained in F(c')) is [STRUCT] and does not involve e0 at all.
* A sanity check of how much of (1.i) is cycle-based: for t(c1) = (9,3,5,3) the faces form a dual path of sum 20, boundary 20 - 6 = 14. Adding a touching
  f' of size 5, 6, 9 gives boundary 17, 18, 21 (when the five faces form a tree). None is a power of 2. So a bare 2.2(1) tree on F(c1)∪{f'} produces no
  contradiction here; (1.i) must rest mainly on Pi_f maximality (f' would extend c1 to a cluster of S_all) plus 2.3 facts at the touching vertex.
  I did not reconstruct the full case list.
Result for 3.11 (1.i): rho = 2 for every certificate that fits the three ingredients above. It does NOT reach 3.
Same bound for (2.i) and (3.i): their clusters only differ in the sizes allowed for f'.
### 3c. Rest of 3.11 using (1.i)
* Case 1, t(c2) = (3): g adjacent to f, consecutive with F(c1) (dist 1), c' = g∪c1 cluster: [STRUCT] with 2.3(1) [B] on {g, 3-face of F(c1)}: dist <= 2.
* Case 1, t(c2) ≠ (3): g in F(c2) a 3-face (dist <= 2), g1 in F(c2) adjacent to g and f (dist 1), g1 ∉ F(c1), "a 3-face meeting both c1 and g1 forces
  V(g1)∩V(c1) ≠ ∅", then (1.i) applied to f' = g1 (dist 1). dist <= 2.
* Case 2: 2.3(5) tree {g, 5-face f1, 3-face f2} and the explicit 16-cycle in c1∪f1∪f2: all in F(c1)∪{g}: dist <= 2.
* Case 5: "c1∪g contains a 16-cycle", g in F(c2) touching c1: [U] with W ⊆ F(c1)∪{g}, dist <= 2.
## 4. Corrections and consequences for radius_argument.md
 
1. Section 1 of that note should use the sharper rule of section 0 here ([B]: invalid only if exactly one of fa, fb is in W).
2. The table row "9..15 ... up to 3 via (1.i) in 3.11 and 3.13(i)" is wrong. Both give rho = 2 on the instances used. The two earlier "candidates for 4" are gone.
3. The note's claim that Lemma 2.10 is cited nowhere in Sections 3-5 is wrong: 3.13(i) cites "the proofs of 2.10 and 2.9". 2.10 is applied with the 17- or 18-face
   g_i := f, so it matters exactly for k in {17, 18}, with center the 3-face f3 at dist 2 and every face in its argument (S(f3), f, f', f'') within dist 2. Its proof also
   uses arcs of f itself (Q1*, Q2* ⊂ g_1 = f), which is only affected when f ∈ {fa, fb} (a seed).
4. Chord caveat checked: the forced edges in 3.13(i)'s steps are paths inside a face of W (2.5(2): path Q ⊂ h_1), so no +1. In 2.9 Case 1 the text says
   "p_3^2 u_4 ∈ E(G)", but p_3^2 does not exist for a 6-face (P^2 has two vertices); this is a typo I could not resolve, and if it is a true chord it is the one place
   a +1 could appear. It sits in the "same arguments as 2.9" line, so it is inherited by 3.13(i).
5. Where radius 3 could still come from for sizes 9..71: only from universal statements applied to a face f* hanging off the far side of a cluster's upper face (e.g. a face
   touching f4's top edge in a (6^3 6) cluster, dist 3). 3.9, 3.13(ii), 3.8 are the places to audit next; 3.11 and 3.13(i) are not.
## 5. Not verified
* The text of (1.i), of the "same arguments as 2.9, 2.10" line, of 3.12, and the p_3^2 typo.
* 3.4, 2.15, 5.4(2-36) proofs are not in the transcription.
* These bounds are on what any proof of the stated shape can use; they are not a re-derivation.
Suggested mechanical check: for each c1 in T1 and each touching position of f' (|f'| in {5,6,9}), build the minimal planar patch and list every cycle of length 4, 8, 16, 32
with its face set. If the minimal face set has dist <= 2 in every case, (1.i) is closed at rho = 2.
 
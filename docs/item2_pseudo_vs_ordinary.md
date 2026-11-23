# Item 2: pseudo (3,9)/(3,10) clusters vs ordinary clusters (status 2026-10-30, evening)
 
Code: `claude/geom.py` (explicit patch geometry; exact cycle-extension sets; own-2^m-cycle filter; stacked (6^3 6)-family builder),
`claude/ext4.py` (pair types added to `hk_exact.max_total` via an `extra_types(k, use_F)` hook; that hook is the only change to hk_exact.py;
ext3.py is the earlier version without the underlined types). Both import `ilps` for CLUSTER_DATA only.
 
## Geometry validation (|V|,|E| of the union of faces, vs the user's script generated from the paper's figures)
The transcribed table in the .md is WRONG for several 5^3 types and the stacked types; the script values are right and my geometry reproduces ALL of them:
(3,5^3) 7,9 | (9,3,5^3) 12,15 | (3,9,3,5^3) 13,17 | (5,9,3,5^3) 15,19 | (5,3,9,3,5^3) 15,20 | (5^3,3,9,3,5^3) 15,21 | (9,5^3,3) 13,16 |
(3,9,5^3,3) 14,18 | (5^3,3,9,5,9,3,5^3) 25,33 | (6;6/3;6)=(6^_3_6) 12,15 | (6^_3_6,5) 15,19 | (6^_3_6,5,3) 16,21 | (6^_3_6,6,3) 17,22 | (6^_9_6) 15,18.
Plus all 19 types without 5^3/underline match the transcript table. (Not reproduced: (66;65;66) 20,25 and (66566) 18,22, which have Omega={0} and cannot matter for pairs.)
* 5^3: triangle glued on the 5-face's free roof edge; where the 5-face touches a 3-face with a face N beyond it, cubicity makes the apex the existing vertex of N (a chord).
* Stacked (6^3 6)-family: L,R = two consecutive 6-faces on f; U = 3-face on the L/R spoke end u (U={u,a,b}, a in L, b in R); cap C (6 or 9) adjacent to L,R,U
  (C = l_a,l_b,r_a,r_b + cap-4 new vertices); (...,5)/(...,5,3)/(...,6,3) continue the chain to the right of R. (6^_9_6) has cap 9.
Lemma 4.1's Omega is a subset of the geometric extension set for every one of these types.
## Results (pairs of one pseudo cluster + one ordinary cluster whose chains are CONSECUTIVE on f, both orientations)
Merged patches that contain a 4/8/16/32/... cycle of their own are impossible and are dropped (no single HK cluster is flagged, 27+5 tested).
* All 40 pairs {(3)^3/2,(3)^7/5,(3,5)^8/3,(3,5)^7/3} x {(6^_3_6),(6^_3_6,5),(6^_3_6,5,3),(6^_3_6,6,3),(6^_9_6)} x {L,R} contain a 16-cycle. Hand check:
  (3,5)^8/3 + (6^3 6): faces 5,9,L(6) form a dual path, 5+9+6 = 20 = 2(3-1)+16 (Lemma 2.2(1)); (3)^7/5 + (6^3 6): faces 3,10,L,U = 22 = 2(4-1)+16;
  (3)^3/2 + (6^3 6): 9,L,R,U (dual graph has the triangle L,R,U) boundary = 9+6+6+3-2*4 = 16.
  This also covers the (3,10) case that Lemma 2.11 (sizes 5,6,9 only) does not state.
* Remaining 36 of 144 active-ordinary pair types: max total(f) for k=17..30 equals the baseline (<= k-4 everywhere; k=17 is exactly 13 = k-4, no margin).
## Still open
* h adjacent to g (the big face) but NOT adjacent to f, or touching via a separating triangle (the real gap; use grow_root around (3,9)/(3,10)).
* (3)^4/3 = (10,3,10) cluster not in the pair model. Pairs only (no three interfering clusters). k > 30 not rerun (hk_exact EXACT_MAX_K=30).
* lit.py sub-cases for k=17,18 and hk_exact.selftest() were not run (lit.py not in project); I used extra=[] there, which is a weaker constraint set, so still an upper bound.
* Lemma 3.14 proves (3,9) disjoint from (3,5^3),(3,5,6,3),(6,3,6),(3,9,3,5^3) and (3,10) from (6,3,6); the own-cycle filter agrees (those consecutive pairs are rejected).
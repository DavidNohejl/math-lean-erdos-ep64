# k=14 degraded-face model: check and correction (2026-10-28)
 
Old k=14 table (eps_table.json before this change) came from `exact_exempt.run(14, [], True)`, which is the k>=19 model applied to k=14:
 * the base cluster set was NOT the paper's T14: the generic single-cluster rule (14+w not in {16,32,64,128}) also admits
   (3,9,5^3,3), (5,9,3,5^3), (5^3,3,9,3,5^3), which HK exclude. With them the *standard* (non-degraded) model has survivors with
   total up to 11 (ch* = +1), contradicting HK, and every old k=14 eps (5/3, 5/3, 7/6, 16/15, ...) is exactly the model with these types admitted.
 * it demanded >= 2 active clusters (S_P). Lemma 5.7's bound is 11 > 10 at k=14, so one-cluster configurations must NOT be dropped.
Corrected model (`k14_v3.py`): base types = ilps.T14 only; T14' (ilps.T14_PRIME) at most one; no >=2-active filter; at most one degraded
(starred) variant, which may be of ANY type whose degraded Omega' avoids {2,18,50,114}; disjoint-detour sumset pruning over S_P clusters
(+beta types), as in exact_exempt. Standard model: no survivor (agrees with HK). Result (max eps over e0 positions):
  (6,3,6) 2/3, (6,3,6,5) 2/3, (6,3,6,5,3) 2/3, (9,3,5) 2/3, (10,3,5) 1/3, (6,3,6,6,3) 1/3, (3,9) 1/6, (3,9,3,5) 1/6, (3,10) 1/15; (9,3,6): 0.
  (sumset over ALL clusters instead of S_P gives smaller values; S_P is the looser, safe choice.)
Files: k14_v3.py (model), k14_check.py (paper-form ILP cross-check, eps per star), eps_table14.py (rebuilds the k=14 rows), eps_loc.json (regenerated).
 
Open: why HK exclude the three 5^3-types from T14 (Section 5 text not retrievable here). The old numbers are an upper bound only if
that exclusion is also valid for degraded faces; if the exclusion is cycle-based it could fail when e0 removes the cycle. Needs the
paper's Lemma for faces of size 14 (and Lemma 3.11 cases 3, 5 which concern (9,3,5^3), (5,9,3,5^3)).
 
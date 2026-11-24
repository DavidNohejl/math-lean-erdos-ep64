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
 
**Resolved (2026-11-24):** Direct check against HK Lemma 5.6 ($|f| = 14$, `HK_paper/erd_s_gy_rf_s_conjecture_for_cubic_planar_graphs.md:1238-1240`) and exact patch detour enumeration across all 39 clusters confirms `c in T14` $\iff$ `2 not in exact_patch_usable_w(c)` (0/39 mismatches; likewise `c in T15` $\iff$ `1 not in exact_patch_usable_w(c)`). Specifically, `(3,9,5^3,3)`, `(5,9,3,5^3)`, and `(5^3,3,9,3,5^3)` all have `2 in usable_w` via their own chain/ear faces (giving a 16-cycle $14 + 2 = 16$); HK's Lemma 4.1 lower-bound table simply omitted `2` to match the Lemma 4.2 template.
- For **non-exempt** clusters on $|f| = 14$, excluding them from `T14` is therefore 100% sound under Hypothesis $E$.
- For the **single exempt** cluster `e`, fixed a silent bug in `calculations/ilp/ilps_e2c.py` (`ub[e] == 0` guard) that had been skipping all 8 clusters whose Lemma 4.1 lower bound omitted `2`. After the fix, `(5^3,3,9,3,5^3)` still has `2` in every degraded variant (never alive at $k = 14$), `(3,9,5^3,3)*4` closes (`-1/6`), `(5,9,3,5^3)*4` survives at `eps = 1/6`, and `(6,3,6,5,3)*4` survives at `eps = 2/3` — total **13 surviving variants** at $k = 14$ (max `2/3`), exported into `calculations/rooted/eps_loc.json`.
 
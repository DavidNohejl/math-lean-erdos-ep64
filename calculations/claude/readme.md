this folder is a claude project

cut3.h - prune patches that already force a cut of <= 2 edges (=> not 3-connected).

eps2.py - degraded excess eps for (a) the main large face L given the position of e0 in its cluster, (b) an extra large face L2 given the chain of faces adjacent to it in the leaf.

grow_face.cpp - grows faces around e0, checks for cycles. This is used to investigate radius R around e0

hk_exact.py - exact-sumset version of the HK "no 2^m-cycle" budget (Section 4 / Section 5 integer programs)

hkrules.py - Heckman-Krakovski discharging, Rules (1)-(15) of Section 5, on a COMPLETE cubic plane graph.

ilps_e.py - Exact, Audited Solver for Heckman-Krakovski (HK) Section 5 Integer Linear Programs
and the Edge-Exempt Variant for Erdős-Gyárfás (EP64).

ilps.py - Exact, Audited Solver for Heckman-Krakovski (HK) Section 5 Integer Linear Programs

ilps(1).py - Heckman-Krakovski (2013) Section 5 integer programs, reproduced.

l2info.py - ???

score_leaf.py - Score a single leaf (or a list of leaves) using the Heckman-Krakovski (HK) rules.

score_patch.py - Rigorous upper-bound scoring for Erdős-Gyárfás audit zone Z.
Measures dual distance from {fa, fb} jointly and bounds boundary inflow under HK rules.

ub_leaf_dp.py - ub_leaf_tight.py with (1) cyclic DP instead of brute force, (2) soundness fixes

ub_leaf_tight.py - Exact hkrules.py-consistent partial-information upper bounds for ub_leaf.py.

ub_leaf.py - partial-information upper bounds for the zone faces of a rooted-enumeration leaf.

#	Weak link	Why it matters	How to solve it
- 1	Radius claim (R = 3 is sufficient). affected_set.md is “medium confidence (?)” on the table; radius_audit_311_313.md only audited 3.11 and 3.13(i), and says 3.9, 3.13(ii), 3.8 are next.	Every enumeration result is only as strong as R. If any HK step reaches distance 4, the zero-witness result doesn’t cover it.	Audit each lemma instance used in Sections 2-5 for the certificate faces it touches, as done for 3.11 and 3.13(i). Then add a mechanical check: for each cluster and touching position, build the minimal patch and list every 4/8/16/32 cycle with its face set.
- 2	Faces of size ≥ 14 inside the zone. grow_face stops at size 13. grow_root handles one degraded cluster plus L/L2 wildcards. The ε(k) bound covers one face, not the other zone faces.	The enumeration is not closed unless a large face with a degraded cluster is bounded jointly with its neighbours.	Prove ε(k) as a lemma (item 3). Then show the zone sum with a wildcard face is below 8, using grow_root leaves with ub_leaf_dp.py. Report the open leaves explicitly.
 -3	ε(k) / delta-slack model for degraded large faces. ilps_e.py uses delta_m_relax = 1 with no derivation (hk_exact.py says so). The k=14 table was already wrong once (k14_check.md), and the exclusion of the three 5³ types from T14 is unexplained.	The slack could be too small. For the k=14 types, the exclusion may only hold when e0 is absent.	Replace the slack by an exact sumset where the defective cluster has a smaller Ω'. Re-derive T14 for k=14, including HK Lemma 3.11 cases 3 and 5, and check that the HK exclusion is cycle-free.
- 4	Pseudo-vs-ordinary cluster interference. HK only proves (3,9)/(3,10) disjointness for specific pairs. item2_pseudo_vs_ordinary.md covers consecutive pairs only. Not covered: a big face h adjacent to g but not to f, separating triangles, (3)^4/3, and three interfering clusters.	The k = 17-30 ILPs assume independence, and k=17 has zero margin (13 = k-4).	Run grow_root around (3,9) and (3,10) for the non-consecutive cases. Add (10,3,10) and triple interactions to the pair model. Rerun k > 30, where EXACT_MAX_K stops.
- 5	Unwritten HK steps: the “same arguments as 2.9, 2.10” line in 3.13(i), the (1.i) proof in 3.11, 3.12 “by inspection”, 3.4 (partly), and 2.15.	If any is false even without e0, the base theorem has a gap, and Lemma E inherits it.	Verify each mechanically with the minimal-patch enumeration (see 1). Treat any failure as a finding.
- 6	Typos and mis-transcriptions: p₃² in 2.9 Case 1 (it doesn’t exist for a 6-face), 3.13(i) printed with 6̲ instead of 3̲, f’ = f missing in (1.i), and the figure table being wrong for several 5³ and stacked types.	A typo can hide a real chord (+1 to the radius) or a wrong cluster shape.	Reconstruct each case from geom.py. Contact the authors about p₃². Keep the geom.py vertex/edge counts as the reference.
- 7	Enumeration soundness and completeness. Cap-hit prefixes remain open (9, 15 and 15 in the table). The enumeration relies on 6-faces never receiving face charge, and ub_leaf_dp has had unsound prunes before.	An “UNSAT” status with open prefixes is not a proof.	Close the open prefixes with deeper split_depth. Add an independent re-implementation and cross-check node counts (you already have grow_sim.html as a port). Add SAT certificates, as your plan says.
- 8	Faces with e0 on a cluster edge for 6-face seeds (≥ 6, ≥ 6 handled “by initial charge ≤ -2”).	This case skips enumeration entirely.	Write out the charge computation, including inflow caps, so it is a stated lemma and not an assertion.
- 9	Lean formalization gap. Planarity in Mathlib is thin, and HK is not formalized.	Doesn’t affect truth, but the Lean proof stays conditional.	Keep it modular: formalize the reduction and the certificate checker first, and trust the certificates only after items 1-7.
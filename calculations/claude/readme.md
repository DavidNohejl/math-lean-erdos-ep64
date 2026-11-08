this folder is a claude project

cut3.h - prune patches that already force a cut of <= 2 edges (=> not 3-connected).

eps2.py - degraded excess eps for (a) the main large face L given the position of e0 in its cluster, (b) an extra large face L2 given the chain of faces adjacent to it in the leaf.

grow_face.cpp - grows faces around e0, checks for cycles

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


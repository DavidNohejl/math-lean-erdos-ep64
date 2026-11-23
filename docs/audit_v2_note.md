# audit_v2: 3.11(1.i) / 3.13(i) re-audit on geom.py geometry (updated after rooted enumeration)
 
## Why v2
The first `audit311_313.py` built patches by hand: at 3-faces the neighbouring roof vertices were not identified (apex degree 4) and the 5^3 ear
apex was a free vertex (geom.py identifies it with a roof vertex). v2 uses `geom.build` (`geomlite.py` = verbatim extract). The first v2 run also
wrongly forbade certificate paths through interior touch vertices; fixed (it was caught by comparing with the rooted enumeration, which reported
"initial patch already has a dyadic cycle" for 12 cases that the audit called unresolved).
 
## Final audit result (audit_v2.py)
* max rho among certified cases = 2 ((5^3,3,9,3,5^3): 1).
* 216 impossible (interior_deg2 168, cor_2.3 45, too_small 3).
* 15 single-segment cases without a cycle inside the patch. 4 are closed by Pi_f maximality (extended chain in S_all: (9,3,5^3) seg0 f'=5,
  (3,9,3,5^3) seg0 f'=5, (6^_3_6) seg0 and seg4 with f'=5). 11 are open: (9,3,5^3) f'=5 on the three interior roof edges, (6^_3_6)
  f'=5,6 on the three interior segments, (6^_3_6) f'=6 on both end segments (extended chain not in S_all).
## Rooted enumeration (enum/mkspec.py + grow_root, no exempt edge, sizes 3,5,6,7,9..13, MAXL = number of frozen large faces)
Patch = cluster + f' as initial face, depth = dual distance from f, R = max depth of placed faces. Leaf = consistent completion with no 4/8/16/32/64 cycle.
* R=2: no leaf with 0 frozen faces, but leaves with 1-2 frozen large faces for all 15 cases (e.g. 5-47 leaves at L2).
* R=3: 0 leaves with <= 1 frozen face for all 15; with 2 frozen faces 12 cases have 0 leaves and 3 have 1 leaf ((9,3,5^3) seg1, seg2; (3,9,3,5^3) seg0), which persist at R=4.
* R=3, 3-4 frozen large faces: leaves exist in all cases (and many more at R=4).
So for these configurations a cycle certificate needs faces at dist 3 (rho = 3) unless some large face sits next to the configuration;
with >= 3 frozen faces no radius helps. Freezing over-approximates (a frozen face may be small), so leaves with frozen faces are not proof of a real configuration.
## Consequence
rho = 2 holds for the certified cases only. For the 11 open cases (and the 4 Pi_f ones, rho 1) the lemma cannot be witnessed by a cycle at rho 2;
local cycles give rho 3, and beyond that it rests on HK's non-local/large-face argument. If the HK proof uses cycles there, the earlier row "9..15: 3 via (1.i)"
and the two "candidates for 4" are back in play.
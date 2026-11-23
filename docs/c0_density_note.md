# Claim F: f-free per-unit density bound rho(s) (no cycle through f, no e0 dependence beyond named certificates)

Setup. f has size s, boundary faces h_i across edge i. Unit i = vertex x_i + edge x_i x_{i+1}. Charge enters f only through V(f) and E(f) (Remark 1), so
ch*(f) = (4-k) + sum_i u_i, with u_i = vg(x_i) + semi(x_i) + adj_i, depending on the sizes of h_{i-1}, h_i, h_{i+1} (and a semi-sender, see below).
Maxima per rule are those of ub_leaf_tight.py (hkrules.py, Rules 1-15). Size classes 3,5,6,7(other),9,10,>=11 (all s>=11 behave alike).
rho(s) = max cycle mean over boundary sequences (Karp, scripts c0_unit.py, c0_cyc.py, c0_cyc2.py). Then ch*(f) <= 4 - k + rho*k.

Results (s >= 11 means every size >= 11, same value):
| constraints | s=9 | s=10 | s>=11 |
|---|---|---|---|
| no adjacent 3-faces only (3-connectivity) | 4/3 | 4/3 | 4/3 |
| + pair/triple cycle facts with certificate W inside the faces around f (f not in W): (5,5), (3,7), (9,9), path triples with p+q+r-4 in {8,16} | 4/3 | 4/3 | 4/3 |
| + semi-sender fact (2.3(3): a 6-face has at most one 3-face neighbour; certificate g,h,g' not containing f) | 1 | 7/6 | 5/4 |

Conclusion. Claim F gives no bound below 1 for s >= 10. The extremal boundary for s >= 11 is the periodic pattern of neighbours (3,5,3,9), (3,5,3,9), ...
Its union-of-faces certificates give lengths 12m+2, 12m+3, 12m+6, 12m+7, never 4, 8, 16, 32, 64, 128. So it is excluded only by cycles that pass through f (the extension sets Omega, f + omega).
For a face f containing e0 with a free e0 edge, every cycle f + omega contains e0. Hence 4 - k/18 (HK 5.5) cannot be recovered f-free, and Tier B needs a base cycle that avoids e0: the boundary of fa u fb (length K = |fa| + |fb| - 2, merged face of G - e0).

Which units lose a local fact when e0 = fa n fb with fa = f: a certificate W (f not in W) is invalid iff fb in W. So only the boundedly many units whose window contains h_0 = fb.

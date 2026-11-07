## Computational Scripts

This folder contains scripts to calculate graph configurations, discharging scoring, and integer linear programs.

## Structure

.
├── ilps.py   # Heckman-Krakovski (2013) Section 5 integer programs, reproduced.
├── lit.py    # Paper-literal sub-case table for |f| in {17, 18} (HK Section 5, eqs. (24)-(58)).

## C++ files
To compile the .cpp files:
g++ -O3 -march=native -fopenmp -o grow4_optimized7 grow4_optimized7.cpp 
Whenever we want to test a new optimization (e.g., forbidden local face adjacencies from Lemma 2.3, bitmasking, or distance-based pruning):Drop the rule into candidate_pre_prune() in test_grow4.cpp.Run ./test_grow4 (takes ~2 seconds).If Test 2 or Test 3 fails, it prints the exact patch state and face size where the optimization disagrees with the baseline. If all three pass, we have a hard guarantee that the optimization never drops a valid branch.   




(base) PS C:\dev\math\lean\erdos-ep-64\calculations> python .\runall.py
2 cases, 2 distinct clusters, 27 (cluster, edge) enumerations, 12 workers; job time limit 120s, root split depth 4, re-split step 2

=== k=19 cluster (5, 3, 9, 3, 5)  (strict = degraded caps everywhere; std3 = non-degraded caps for faces at depth>=3)
e0         leaves eps_main  strict  >=8    std3  >=8
(0, 4)          3        0    3.67    0    3.17    0
(1, 2)          5        0    3.33    0    2.83    0
(2, 3)          1      1/3    1.67    0    1.67    0
(2, 5)          4        0    5.00    0    3.67    0
(3, 4)          4        0    3.33    0    2.83    0
(3, 11)        11        0    6.17    0    4.83    0
(6, 7)          4        0    5.00    0    3.67    0
(7, 8)          1      1/3    1.67    0    1.67    0
(7, 12)         4        0    3.33    0    2.83    0
(8, 9)          9        0    5.00    0    4.33    0
(8, 14)         4        0    3.33    0    2.83    0
(9, 10)         0        0    0.00    0    0.00    0
(10, 11)        0        0    0.00    0    0.00    0
(13, 14)        0        0    0.00    0    0.00    0
  -> worst strict 6.17, worst std3 4.83; CLOSED(strict)

=== k=19 cluster (6, 3, 6, 5, 3)  (strict = degraded caps everywhere; std3 = non-degraded caps for faces at depth>=3)
e0         leaves eps_main  strict  >=8    std3  >=8
(0, 5)          0      1/3    0.00    0    0.00    0
(1, 2)          0        0    0.00    0    0.00    0
(2, 3)          7      1/2    9.17    1    7.17    0
(2, 6)          0        0    0.00    0    0.00    0
(3, 4)          0      1/3    0.00    0    0.00    0
(3, 9)          0        0    0.00    0    0.00    0
(4, 5)          0      1/3    0.00    0    0.00    0
(7, 8)          0      1/3    0.00    0    0.00    0
(8, 9)          0        0    0.00    0    0.00    0
(8, 12)         0      1/3    0.00    0    0.00    0
(10, 11)        0        0    0.00    0    0.00    0
(11, 12)        9      1/3    7.67    0    6.33    0
(11, 13)       15        0    6.67    0    5.33    0
  -> worst strict 9.17, worst std3 7.17; CLOSED(std3 only)


  TODO: check that grow_root didnt silently drop anything! Might have to rujn on top of L=2 if they did.
  Nothing you’ve already computed is wrong, because raising MAXL only adds leaves and leaves the old ones untouched. The nL ≤ 2 leaves from your runs stay valid. The open question is whether the extra leaves with a fourth large face push the maximum zone score above what you already have.

You can triage from the logs you already have. Each run prints leaves by #L2: 0:… 1:… 2:….

A root with no nL=2 leaves, and where the search never reached nL=2: the cap probably never blocked a placement, so I’d treat it as clean. Your logs can’t show nodes that reached nL=2 but were all pruned, so this is a heuristic, not a proof.
A root with nL=2 leaves: the cap almost certainly blocked placements below those nodes, because any node at nL=2 with a free run refuses the freeze. Those roots are the ones to rerun with --maxl 3.

The nL=2 subtrees are usually much smaller than the nL=0 bulk, since a frozen run is never expanded. So the rerun may cost far less than the original several days. I can’t tell without timings from a few roots.

Start with the two or three cheapest roots that have nL=2 leaves, and compare the maximum score against the MAXL=2 result.

If the maximum is unchanged and the nL=3 leaves score no higher: that is decent evidence the cap isn’t hiding anything. It is evidence only, because it doesn’t prove that no configuration with four or more large faces matters.
If the maximum rises: then the days of runs weren’t complete for those roots, and you’d rerun only those roots.
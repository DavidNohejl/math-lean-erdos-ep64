This folder contains script to calculate graph configuration and discharging scoring

g++ -O3 -march=native -fopenmp -o grow4_optimized7 grow4_optimized7.cpp 


Whenever we want to test a new optimization (e.g., forbidden local face adjacencies from Lemma 2.3, bitmasking, or distance-based pruning):Drop the rule into candidate_pre_prune() in test_grow4.cpp.Run ./test_grow4 (takes ~2 seconds).If Test 2 or Test 3 fails, it prints the exact patch state and face size where the optimization disagrees with the baseline. If all three pass, we have a hard guarantee that the optimization never drops a valid branch.   
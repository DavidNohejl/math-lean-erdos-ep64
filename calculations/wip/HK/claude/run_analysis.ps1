mkdir logs -ErrorAction SilentlyContinue

# k=19 (eps 1/2)
foreach ($c in "6,3,6,5,3","5,3,9,3,5") {
     Write-Output("19", $c)
     python run_cluster.py $c 0.5 --std-depth 3 --r4 *> "logs/k19_$($c -replace ',','').txt" 
    }

# k=17 (eps 2/3)
foreach ($c in "6,3,6,5,3","5,3,9,3,5","6,3,6","3,9,3,5,3","3,9,3,5","9,3,5,3","9,3,5","6,3,6,6,3") {
     Write-Output("17", $c)
     python run_cluster.py $c 0.6667 --std-depth 3 --r4 *> "logs/k17_$($c -replace ',','').txt"
     }

# k=14 (eps 5/3, guessed rule)
foreach ($c in "6,3,6,5","6,3,6","9,3,5","3,9","3,10","10,3,5","9,3,6") {
     Write-Output("14", $c)
     python run_cluster.py $c 1.6667 --std-depth 3 --r4 *> "logs/k14_$($c -replace ',','').txt"
     }
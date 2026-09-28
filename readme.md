## EP64
Erdos problem 64 - Erdos-Gyrfas conjecture.

Does every finite graph with minimum degree at least 3 contain a cycle of length $2^𝑘$ for some $𝑘 ≥2$?



## Running locally 
Because this repo depends on math-lean-erdos-basic git repo, this is workaround to use local folder instead

# 1. Ensure the directory exists
New-Item -ItemType Directory -Force -Path .lake\packages | Out-Null

# 2. Remove any cached git clone of erdos-basic
Remove-Item -Recurse -Force .lake\packages\erdos-basic -ErrorAction SilentlyContinue

# 3. Create a junction pointing to your local basic project
New-Item -ItemType Junction -Path .lake\packages\erdos-basic -Target ..\erdos-basic


lake env leanblueprint

Then workflow is
lake build
leanblueprint web
lake exe checkdecls blueprint/lean_decls
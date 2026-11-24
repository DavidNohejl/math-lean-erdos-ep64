# EP64 — Erdős–Gyárfás Conjecture

> Does every finite graph with minimum degree at least 3 contain a cycle of length $2^k$ for some $k \ge 2$?

This repository combines a **Lean 4 formalization + LeanBlueprint** of structural reductions for minimal cubic counterexamples with a **Python/C++ computational suite** investigating the edge-avoiding variant (Hypothesis $E$) of the Heckman–Krakovski (2013) discharging proof for 3-connected cubic planar graphs.

## Start Here

- **[INDEX.md](INDEX.md)** — Complete map of every Lean module, ILP solver, C++ patch enumerator, HK paper check, audit, and research note.
- **[ISSUES.md](ISSUES.md)** — Single tracker for all unresolved issues across the computational proof, certificates, and Lean formalization.
- **[status.md](status.md)** — Detailed notes on the Lean 4 3-connectivity formalization and open hypotheses.
- **[docs/notation_dictionary_and_master_cluster_taxonomy.md](docs/notation_dictionary_and_master_cluster_taxonomy.md)** — Notation dictionary and 34-cluster Heckman–Krakovski taxonomy.
- **[docs/windows_blueprint_setup.md](docs/windows_blueprint_setup.md)** — Local `erdos-basic` junction setup and Windows `doc-gen4` + `leanblueprint` build guide.

## Top-Level Layout

```text
.
├── INDEX.md                 # Master project index
├── ISSUES.md                # Unresolved issues tracker
├── status.md                # Lean proof status
├── DavidNohejl/Erdos/       # Lean 4 formalization
├── blueprint/               # LeanBlueprint LaTeX sources
├── home_page/               # GitHub Pages landing site
├── HK_paper/                # HK (2013) curated transcript, Fig. 2/3 tables, Lemma 5.4 check
├── calculations/            # Active Python (uv) & C++ scripts (ilp, rooted, r3_closure, density, geometry)
├── audits/                  # Radius & HK Lemma 3.11 / 3.13 audits
├── docs/                    # Research notes & setup documentation
└── tools/                   # Run monitors (PowerShell) & literature scoop tracker
```

## Quick Commands

### Lean 4 & Blueprint
```powershell
lake build
leanblueprint pdf        # run before web so bibliography resolves
leanblueprint web
lake exe checkdecls blueprint/lean_decls
leanblueprint serve      # http://localhost:8000
```

### Computational Suite (Python / `uv` + C++)
```powershell
# Active ILP & pseudocluster verification
python calculations/ilp/ilps_e2c.py
python calculations/ilp/test_single_shift.py
python calculations/ilp/check_pseudo_disjoint.py

# Compile rooted C++ enumerator (from calculations/rooted/)
g++ -O3 -std=c++17 -o grow_root.exe grow_root.cpp

# Optional: enable Discord progress + ETA notifications for all long-running scripts
Copy-Item .env.example .env   # then set DISCORD_WEBHOOK=... inside .env (gitignored)
```

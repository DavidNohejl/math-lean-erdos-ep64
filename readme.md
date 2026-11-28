# EP64 — Erdős–Gyárfás Conjecture

> Does every finite graph with minimum degree at least 3 contain a cycle of length $2^k$ for some $k \ge 2$?

This repository combines a **Lean 4 formalization + LeanBlueprint** of structural reductions for minimal cubic counterexamples with a **paper draft and computational verification suite** proving the edge-avoiding variant (Hypothesis $E$) of Heckman–Krakovski (2013) — and thereby removing the 3-connectivity assumption for all cubic planar graphs — via the **Universal Virtual-11 Reduction**.

> **Project Status (Nov 2026 — Wrapped Up / Archived):**
> Our independent Universal Virtual-11 proof (removing 3-connectivity from Heckman–Krakovski's $2^m$-cycle bound, $2 \le m \le 7$) is complete and mechanically verified in [`paper/erdos_gyarfas_cubic_planar.pdf`](paper/erdos_gyarfas_cubic_planar.pdf) and [`calculations/density/verify_virtual11_complete.py`](calculations/density/verify_virtual11_complete.py).
> Note that Seth Rehwaldt independently posted a stronger preprint on November 25, 2026 ([`aixiv.261126.000002v1.0`](https://aixiv.science/pdf/aixiv.261126.000002v1.0.pdf)) establishing the sharp $\{C_4, C_8, C_{16}, C_{32}\}$ bound for all cubic planar graphs (as well as planar claw-free $C_{64}$ and general planar $C_3/C_5/C_6$-free $C_{16}$ theorems). We are publishing this repository as a clean, reproducible record of our Virtual-11 reduction, HK (2013) audit/errata verification, and Lean 4 work.

## Start Here

- **[paper/erdos_gyarfas_cubic_planar.pdf](paper/erdos_gyarfas_cubic_planar.pdf)** ([`.tex`](paper/erdos_gyarfas_cubic_planar.tex)) — Standalone manuscript draft for the Universal Virtual-11 Reduction.
- **[docs/virtual11_proof_and_audit.md](docs/virtual11_proof_and_audit.md)** — Proof summary, adversarial bug-hunt (`BH1`–`BH5`) results, and minimal 161-state variant.
- **[INDEX.md](INDEX.md)** — Complete map of every Lean module, ILP solver, C++ patch enumerator, HK paper check, audit, and research note.
- **[ISSUES.md](ISSUES.md)** — Tracker for all computational, certificate, and Lean formalization items.
- **[status.md](status.md)** — Detailed notes on the Lean 4 3-connectivity formalization and open hypotheses.
- **[docs/notation_dictionary_and_master_cluster_taxonomy.md](docs/notation_dictionary_and_master_cluster_taxonomy.md)** — Notation dictionary and 34-cluster Heckman–Krakovski taxonomy.
- **[docs/windows_blueprint_setup.md](docs/windows_blueprint_setup.md)** — Local `erdos-basic` junction setup and Windows `doc-gen4` + `leanblueprint` build guide.

## Top-Level Layout

```text
.
├── paper/                   # Standalone LaTeX manuscript & compiled PDF (Universal Virtual-11)
├── INDEX.md                 # Master project index
├── ISSUES.md                # Issues tracker
├── status.md                # Lean proof status
├── DavidNohejl/Erdos/       # Lean 4 formalization
├── blueprint/               # LeanBlueprint LaTeX sources
├── home_page/               # GitHub Pages landing site
├── HK_paper/                # HK (2013) curated transcript, Fig. 2/3 tables, Lemma 5.4 check
├── calculations/            # Python (uv) & C++ scripts (density, ilp, rooted, r3_closure, geometry)
├── audits/                  # Radius & HK Lemma 3.11 / 3.13 audits
├── docs/                    # Research notes & setup documentation
└── tools/                   # Run monitors (PowerShell) & literature scoop tracker
```

## Quick Commands

### Universal Virtual-11 Verifiers (Python)
```powershell
# Standalone stdlib verifier: rho = 17/18 potential certificate + small seeds (0.5s)
python calculations/density/verify_e4_virtual11.py

# Minimal Lean-ready stdlib verifier: 161 states, 838 edges, rho = 47/48 (0.6s)
python calculations/density/verify_virtual11_minimal.py

# Full 5-stage end-to-end verifier (potential, BH2 gluings/Lemma 2.15, BH3 561 pairs, BH4 55/55 STD ILPs, BH1/BH5 graphs)
uv --directory calculations run python density/verify_virtual11_complete.py
```

### Lean 4 & Blueprint
```powershell
lake build
leanblueprint pdf        # run before web so bibliography resolves
leanblueprint web
lake exe checkdecls blueprint/lean_decls
leanblueprint serve      # http://localhost:8000
```

### Additional Computational Scripts (Python / `uv` + C++)
```powershell
# HK §5 & Hypothesis E ILP & pseudocluster verification
python calculations/ilp/ilps_e2c.py
python calculations/ilp/test_single_shift.py
python calculations/ilp/check_pseudo_disjoint.py

# Compile rooted C++ enumerator (from calculations/rooted/)
g++ -O3 -std=c++17 -o grow_root.exe grow_root.cpp

# Optional: enable Discord progress + ETA notifications for all long-running scripts
Copy-Item .env.example .env   # then set DISCORD_WEBHOOK=... inside .env (gitignored)
```

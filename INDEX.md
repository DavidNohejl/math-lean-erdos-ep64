# Project Index — Erdős Problem 64 (`erdos-ep-64`)

Master navigation map for the **Erdős–Gyárfás Conjecture** research repository: Lean 4 formalization, LeanBlueprint, Heckman–Krakovski (HK 2013) discharging verification, and the Hypothesis $E$ (edge-avoiding dyadic cycle) computational pipeline.

---

## Architecture at a Glance

```text
erdos-ep-64/
├── readme.md                  # Quickstart & overview
├── INDEX.md                   # This file (complete project map)
├── ISSUES.md                  # Single source of truth for all unresolved issues
├── status.md                  # Lean 4 3-connectivity proof status & open hypotheses
├── DavidNohejl/Erdos/         # Lean 4 formalization (15 tracked modules)
├── blueprint/                 # LeanBlueprint LaTeX sources & dependency graph
├── paper/                     # Standalone LaTeX manuscript & compiled PDF (Universal Virtual-11)
├── home_page/                 # Jekyll site for GitHub Pages
├── HK_paper/                  # Transcribed HK (2013) paper, Fig. 2/3 tables, Lemma 5.4 check
├── calculations/              # Unified Python (uv) & C++ computational workspace
│   ├── ilp/                   # Active HK §5 & Hypothesis E ILP solvers + pseudocluster check
│   ├── rooted/                # Rooted patch enumerator (C++), discharging, & leaf scoring
│   ├── r3_closure/            # Self-contained R=3 closure harness (grow_root_fast.cpp)
│   ├── density/               # Claim F f-free per-unit density bounds (c0_*)
│   └── geometry/              # Exact cluster geometry & consecutive pair extensions
├── audits/                    # Edge-level radius & HK Lemma 3.11 / 3.13 audits
├── docs/                      # Consolidated research notes, taxonomy, & setup guides
└── tools/                     # PowerShell run monitors + literature scoop tracker
```

---

## 1. Active Computational Pipeline (`calculations/`)

Python environment is managed with `uv` via `calculations/pyproject.toml` and `calculations/uv.lock` (Python `3.13`, `numpy`, `scipy`).

### 1.1 Edge-Avoidance ILPs & Pseudocluster Disjointness (`calculations/ilp/`)
Core active verification of Heckman–Krakovski §5 discharging under Hypothesis $E$ (every dyadic cycle uses exempt edge $e_0$):

| File | Purpose | Typical Run |
| :--- | :--- | :--- |
| `calculations/ilp/ilps_e2c.py` | **Canonical HK §5 + Hypothesis $E$ ILP solver** using all 36 verified §8.3 patches (standard vs. per-edge degraded) | `python calculations/ilp/ilps_e2c.py [--pseudo]` |
| `calculations/ilp/check_pseudo_disjoint.py` | Exhaustive planar gluing verifier for pseudocluster disjointness at $k \in \{17, 18, 19\}$ (Case 1 $r_2=0$ & Case 2 $r_2 \ge 1$) | `python calculations/ilp/check_pseudo_disjoint.py` |
| `calculations/ilp/test_single_shift.py` | Tests $k \in \{17, 18\}$ (std & exempt) with zero `PSEUDO_M`, combining 9-face counting and single-pseudocluster shift | `python calculations/ilp/test_single_shift.py` |
| `calculations/ilp/run_two_open.py` | Runs $R=3$ `grow_root_fast` parallel enumeration + `ub_leaf_dp` leaf scoring for the 2 worst exempt edges | `python calculations/ilp/run_two_open.py` |
| `calculations/ilp/export_eps_loc.py` | Regenerates `calculations/rooted/eps_loc.json` directly from `ilps_e2c.py` across all 36 §8.3 patches | `python calculations/ilp/export_eps_loc.py` |
| `calculations/ilp/open_two/` | Generated `.spec` and `.leaves` files for `(5,3,9,3,5^3)@(4,5)` and `(6,3,6)@(3,4)` | — |
| `calculations/ilp/ilps.py` | Baseline HK §5 ILP reproduction (`CLUSTER_DATA`, `T14`, `lemma_5_7_bound`; imported by `calculations/geometry/`) | `python calculations/ilp/ilps.py` |

### 1.2 Rooted Patch Enumeration & Discharging (`calculations/rooted/`)
Enumerates planar patches around a degraded cluster or root face up to dual radius $R$, pruning dyadic cycles and $\le 2$-edge cuts, then bounds zone charge via HK Rules (1)–(15):

| File | Purpose |
| :--- | :--- |
| `calculations/rooted/grow_root.cpp` | C++ rooted patch enumerator around a degraded cluster (`g++ -O3 -std=c++17 -o grow_root.exe grow_root.cpp`) |
| `calculations/rooted/grow_face.cpp` | C++ exhaustive face-growing enumerator around $e_0$ up to radius $R$ (`g++ -O3 -march=native -fopenmp -o grow_face.exe grow_face.cpp`) |
| `calculations/rooted/cut3.h` | Shared C++ header pruning patches that force a $\le 2$-edge cut (violating 3-connectivity) |
| `calculations/rooted/hkrules.py` | Exact implementation of Heckman–Krakovski discharging Rules (1)–(15) |
| `calculations/rooted/mkpatch.py` | Generates `.spec` input files for `grow_root` from cluster specs and $e_0$ positions |
| `calculations/rooted/score_leaf.py` | Parses and scores `grow_root` leaves using `hkrules.py` |
| `calculations/rooted/score_patch.py` | Rigorous upper-bound scoring for audit zone $Z$ around $\{f_a, f_b\}$ |
| `calculations/rooted/ub_leaf.py` | Partial-information upper bounds for zone faces of a rooted-enumeration leaf |
| `calculations/rooted/ub_leaf_tight.py` | Tight `hkrules.py`-consistent partial-information upper bounds |
| `calculations/rooted/ub_leaf_dp.py` | Cyclic-DP version of `ub_leaf_tight.py` with soundness fixes |
| `calculations/rooted/eps2.py` & `eps_loc.json` | Degraded excess $\varepsilon$ lookup for main large face $L$ and extra large faces $L_2$ |
| `calculations/rooted/l2info.py` | Extracts adjacent face chains along frozen $L_2$ boundary runs |
| `calculations/rooted/k14_v3.py` | Paper-form $k=14$ degraded-face check (see `docs/k14_check.md`) |
| `calculations/rooted/runall_v4.py` | Parallel batch runner with prefix-splitting, caching, and `status.json` for `tools/monitor.ps1` |
| `calculations/rooted/maxl_sweep.py` | Issue `E1` triage runner comparing leaves & `ub_leaf_dp` scores across increasing `MAXL` values |
| `calculations/rooted/run_cluster.py` | Single-cluster enumeration + scoring wrapper |
| `calculations/rooted/grow_sim.html` | Interactive browser-based face-growing patch simulator |

### 1.3 Self-Contained $R=3$ Closure Harness (`calculations/r3_closure/`)
Reproducible closure tests for `(cluster, segment, |f'|, fedge)` rows at $R=3$. Keeps its own local copies of helper modules and runs via `os.chdir(HERE)`:

| File | Purpose |
| :--- | :--- |
| `calculations/r3_closure/r3_close.py` | End-to-end closure runner (`python calculations/r3_closure/r3_close.py list` or `ROW MAXL`) |
| `calculations/r3_closure/grow_root_fast.cpp` | Optimized C++ rooted enumerator producing identical search tree/leaves to `grow_root.cpp` |
| `calculations/r3_closure/grow_root.cpp` | Reference C++ rooted enumerator for cross-checking `grow_root_fast.cpp` |
| `calculations/r3_closure/{audit_v2,eps2,geomlite,hkrules,mkspec,score_leaf,ub_leaf,ub_leaf_tight}.py`, `cut3.h`, `eps_loc.json` | Self-contained local support modules for `r3_close.py` |

### 1.4 Density Bounds — Claim F (`calculations/density/`)
Lemma-free / local-cycle per-unit charge density bounds $\rho(s)$ (see `docs/c0_density_note.md`):

| File | Purpose |
| :--- | :--- |
| `calculations/density/c0_unit.py` | Lemma-free per-unit charge density bound $\rho_F(s)$ entering a face $f$ of size $s$ |
| `calculations/density/c0_cyc.py` | $\rho(s)$ refined with local pair/triple cycle exclusions |
| `calculations/density/c0_cyc2.py` | $\rho_C(s)$ max cycle mean with structural + local cycle exclusions |
| `calculations/density/verify_e4_virtual11.py` | Standalone stdlib verifier for E4 Virtual-11 Lemma 3 ($\rho = 17/18$ rational potential certificate, small seeds $k \in \{3..6\}$, exact $\Delta(|f_a|)$ penalties) |
| `calculations/density/verify_virtual11_minimal.py` | Minimal Lean-ready stdlib verifier for Lemma 3 (**161 states, 838 edges**, 6 face classes, $\rho = 47/48$ / $\rho = 23/24$, dropping Lemma 2.9(1), Lemma 3.8, ear quads, and 2 Cor. 3.3 chains) |
| `calculations/density/verify_virtual11_complete.py` | **Master 5-stage Universal Virtual-11 verifier** (Lemma 3 potential + BH2 Lemma 2.15/Cor. 3.3/`sg=3` + BH3 561 zero-chord pairs + BH4 55/55 STD §5 ILPs + BH1/BH5 graph suite) |

### 1.5 Exact Geometry & Pair Extensions (`calculations/geometry/`)
Exact sumset and consecutive pseudo-vs-ordinary pair-extension checks (see `docs/item2_pseudo_vs_ordinary.md`):

| File | Purpose |
| :--- | :--- |
| `calculations/geometry/geom.py` | Explicit patch geometry & exact cycle-extension sets $\Omega$ for cluster chains (including $5^3$ and stacked types) |
| `calculations/geometry/hk_exact.py` | Exact-sumset version of the HK "no $2^m$-cycle" budget |
| `calculations/geometry/hk_pair_ext.py` | Consecutive pseudo-vs-ordinary pair types for `hk_exact.max_total` |
| `calculations/geometry/hk_pair_ext_missing.py` | Extension covering missing/non-consecutive pair interactions |
| `calculations/geometry/ext3.py` | Pair extension check using `geom.py` geometry |
| `calculations/geometry/ext4.py` | Extended pair check including underlined/stacked (`geom.STACK`) cluster types |

---

## 2. HK (2013) Paper Reference & Verification (`HK_paper/`)

| File | Purpose |
| :--- | :--- |
| `HK_paper/erd_s_gy_rf_s_conjecture_for_cubic_planar_graphs.md` | Full curated Markdown transcript & verified §8.3 tables of Heckman & Krakovski (2013) |
| `HK_paper/verify_lemma_5_4.py` | Independent verification of HK Lemma 5.4 cluster charges via Rules (1)–(15) |
| `HK_paper/fig2_table.py` | Programmatic verification & geometry generation for HK Figure 2 clusters |
| `HK_paper/fig3_table.py` | Programmatic verification & geometry generation for HK Figure 3 clusters |
| `HK_paper/drawgraph_second_figure.py` | Matplotlib renderer for HK Figure 2 cluster diagrams |
| `HK_paper/drawgraph_third_figure_v2.py` | Matplotlib renderer for HK Figure 3 cluster diagrams (v2) |

---

## 3. Radius & Lemma Audits (`audits/`)

| File | Purpose |
| :--- | :--- |
| `audits/radius_audit_311_313.md` | Edge-level audit report for HK Lemmas 3.11(1.i) and 3.13(i) dual-distance reach |
| `audits/audit_v2.py` | Geometry-backed re-audit of HK 3.11(1.i) and 3.13(i) using `geomlite.py` |
| `audits/classify_audit_v2.py` | Classifies surviving cases from `audit_v2.py` against $\mathfrak{S}_{\text{all}}$ |
| `audits/drive_v2.py` | Driver building specs via `mkspec_v2.py` and invoking `grow_root` on audit cases |
| `audits/mkspec_v2.py` | Spec generator for `(cluster, segment,` $\lvert f' \rvert$`)` patches |
| `audits/geomlite.py` | Verbatim extract of `geom.py` patch builders (`UF`, `parse`, `build`, `build_stack`) |
| `audits/audit311_313.py` | Original hand-built patch audit script (kept for reference against `audit_v2.py`) |

---

## 4. Lean 4 Formalization (`DavidNohejl/`) & Blueprint (`blueprint/`)

See `status.md` for detailed proof status and open hypotheses (`hBal`, `TSideRun`, `small_seed`, `unbalanced_chord`).

### Lean Modules (`DavidNohejl/Erdos/`)
- `EP64.lean` — Top-level entry module (`erdos_gyarfas_full_conjecture` statement)
- `EP64/Basic.lean` — Core definitions (`IsCubicMinimalCounterExample`, `AvoidsDyadic`, `CycleLengths`, etc.)
- `EP64/Walks.lean` — Walk/path lifting and dart support utilities
- `EP64/InducedDegree.lean` — Induced subgraph degree lemmas
- `EP64/PendantComponent.lean` — Pendant component cardinality and exit bounds
- `EP64/CutVertex.lean` — Cut-vertex elimination (`minimal_ce_no_cut_vertex` given `hBal`)
- `EP64/TwoCut.lean` — 2-cut partition, cut-shifting, and minimal two-attachment gadget extraction
- `EP64/Gadget.lean` — `TwoAttachmentGadget` properties and port-suppressed `reducedGraphPQ`
- `EP64/PairGap.lean` — Lens gap lemmas and crossing cycle properties
- `EP64/ExistSeed.lean` — Seed cycle existence on $S$-side and $T$-side (`T_scale_of_seed`)
- `EP64/ChordResolution.lean` — Cycle splitting and chord shortcut resolution
- `EP64/GadgetImpossible.lean` — `no_shared_exit`, `no_adjacent_ports`, and `two_attachment_gadget_impossible`
- `EP64/ThreeConnectivity.lean` — Conditional `minimal_counterexample_is_three_connected`
- `EP64/EdgeAvoidance.lean` — Edge-avoiding dyadic cycle reduction (`PlanarCubicMap`, `HasAvoidingPow2Cycle`, skew-symmetry/discharging setup)
- `EP64/Status.lean` — Explicit bundle `TwoCutReductionHypotheses` & `full_reduction_status`

### Blueprint (`blueprint/src/`) & Website (`home_page/`)
- `blueprint/src/content.tex` — Main blueprint introduction, definitions, and chapters
- `blueprint/src/edge_avoidance.tex` — Hypothesis $E$ / edge-avoidance chapter
- `blueprint/src/gadget_extraction.tex` & `gadget_impossibility.tex` — Two-attachment gadget chapters
- `blueprint/src/wip.tex` — Active work-in-progress blueprint notes
- `blueprint/src/print.tex`, `web.tex`, `references.bib`, `macros/` — Print/web build configuration
- `home_page/` — Jekyll landing page & GitHub Actions workflows (`.github/workflows/ci.yml`, `blueprint.yml`)

---

## 5. Research Notes & Setup Guides (`docs/`)

| File | Topic |
| :--- | :--- |
| `docs/notation_dictionary_and_master_cluster_taxonomy.md` | Complete symbol dictionary and 34-cluster HK $\mathfrak{S}_{\text{all}}$ taxonomy table |
| `docs/affected_set.md` | Audit zone analysis: which faces $e_0$ can affect across HK Sections 2–5 |
| `docs/audit_v2_note.md` | Summary of `audit_v2` re-audit on `geom.py` geometry |
| `docs/c0_density_note.md` | Claim F: $f$-free per-unit density bound $\rho(s) = 17/18$ & Virtual-11 summary |
| `docs/virtual11_proof_and_audit.md` | Complete draft of Universal Virtual-11 Reduction (Hypothesis $E \leftarrow$ standard HK) & adversarial bug-hunt checklist (`BH1`–`BH5`) |
| `docs/item2_pseudo_vs_ordinary.md` | Interference analysis for pseudo `(3,9)`/`(3,10)` vs. ordinary clusters |
| `docs/k14_check.md` | Check and correction of the $k=14$ degraded-face model |
| `docs/windows_blueprint_setup.md` | Windows 11 / MSYS2 / `doc-gen4` + `leanblueprint` build & troubleshooting guide |

---

## 6. Operations & Monitoring Tools (`tools/`)

| File | Purpose |
| :--- | :--- |
| `tools/discord_progress.py` | Shared stdlib-only Discord webhook live progress embed + rolling ETA reporter (used by all long-running Python scripts; reads `DISCORD_WEBHOOK` from env or `.env`) |
| `tools/monitor.ps1` | Live progress monitor & Discord webhook reporter for `runall_v4.py` (reads `cache\status.json`) |
| `tools/discord.ps1` | One-shot Discord status ping for a specific cache run directory |
| `tools/pending.ps1` | Inspects pending split prefixes in `cache\*_L2.d` directories |
| `tools/runing_grow.ps1` | Lists active `grow_root.exe` processes and command lines |
| `tools/kill.ps1` | Stops running `python` / worker processes |
| `tools/scoop/scoop_check.py` | Daily arXiv / OpenAlex / GitHub literature monitor ("have we been scooped?"), writing `scoop_report.md` & `scoop_state.json` |

---

## 7. Unresolved Issues

All open mathematical, computational, certificate, and Lean 4 formalization issues are tracked in one place: **[`ISSUES.md`](ISSUES.md)** (`E1`–`E7`, `P1`–`P3`, `L1`–`L3`).

# Unresolved Issues Tracker — `erdos-ep-64`

Single source of truth for all open mathematical, computational, certificate, and Lean 4 formalization issues.

---

## Dashboard

| ID | Track | Issue | Priority | Status |
| :--- | :--- | :--- | :---: | :---: |
| **E1** | Edge-Avoidance | `MAXL = 2` cutoff is binding on rooted enumerations (`636_3_4`, `53935e_4_5`) | **Blocker** | `OPEN` |
| **E2** | Edge-Avoidance | Radius claim ($R = 3$ sufficiency) not audited for all HK §§2–5 lemmas | **Blocker** | `PARTIAL` |
| **E3** | Edge-Avoidance | $k \in \{14, 17, 18\}$ ILP closure & exact `epsL` / $T_{14}$ derivation | **Blocker** | `IN PROGRESS` |
| **E4** | Edge-Avoidance | Seed faces $f_a, f_b$ with $\lvert f \rvert \ge 6$ (`e0` on $\partial f$) need explicit charge/base-cycle lemma | **High** | `OPEN` |
| **E5** | Edge-Avoidance | Pseudo-vs-ordinary interference beyond consecutive pairs (`(3)^4/3`, non-consecutive, triples, $k > 30$) | **High** | `PARTIAL` |
| **E6** | Edge-Avoidance | Unwritten HK steps & paper typos ("by inspection", $p_3^2$ in 2.9, 3.13(i) typo) | **Medium** | `PARTIAL` |
| **E7** | Edge-Avoidance | Cap-hit prefixes in `grow_face` ($R = 3$, sizes $\le 13$) & joint large-face zone closure | **High** | `OPEN` |
| **P1** | Proof Recording | Export verifiable proof certificates (`certificates/` manifest, verifier, witness trees) | **High** | `OPEN` |
| **P2** | Proof Recording | `run_two_open.py` upgraded to parallel `grow_root_fast` + `ub_leaf_dp` + Discord ETA | **Medium** | `CLOSED` |
| **P3** | Proof Recording | Independent second implementation cross-check (node/leaf parity against `grow_root_fast.cpp`) | **Medium** | `OPEN` |
| **L1** | Lean 4 | Remove `NoBalancedBridge` (`hBal`) via edge contraction (Ducoffe–Dumitru Lemma 2.1) | **High** | `OPEN` |
| **L2** | Lean 4 | Open two-cut hypotheses (`TSideRun`, `small_seed`, `unbalanced_chord`) | **High** | `OPEN` |
| **L3** | Lean 4 | Planarity & HK discharging formalization gap (currently conditional in Lean) | **Low** | `OPEN` |

---

## 1. Edge-Avoidance / Hypothesis $E$ Computational Proof (`E1`–`E7`)

### `E1` — `MAXL = 2` cutoff is binding on rooted enumerations
- **Priority:** Blocker | **Status:** `OPEN`
- **Details:** `grow_root` only allows freezing up to `MAXL` extra large ($\ge 14$) faces (`L2`); once `nL == MAXL`, `FREEZE` is skipped. Sweeps with `calculations/rooted/maxl_sweep.py` (`ub_leaf_dp`, `epsL = 2/3`) confirmed that **`MAXL = 2` hides significantly higher-scoring leaves on every tested root**:
  - **`53935e_4_5` (`R = 3`):** `L = 2, 3` max `2.00` (1 leaf) → `L = 4` max `3.33` (2 leaves) → `L = 5` max `4.73` (52 leaves, `207,112` nodes in 18.6s).
  - **Top 5 cheapest cached `nL = 2` roots (`L = 2 → 3 → 4`, `strict / std3`):**
    - `63653_11_12`: `8.00 / 6.67` (`L=2,3`) → `10.00 / 7.33` (`L=4`, 152 leaves)
    - `53935_3_4` & `53935_8_14`: `4.00 / 3.50` (`L=2,3`) → `10.67 / 7.67` (`L=4`, 73 leaves)
    - `53935_2_3`: `2.00 / 2.00` (`L=2`) → `5.67 / 4.33` (`L=3`) → `10.33 / 7.67` (`L=4`, 78 leaves)
    - **`63653_2_3`**: `9.33 / 7.33` (`L=2`, 7 leaves) → `11.00 / 8.50` (`L=3`, 150 leaves) → `11.00 / 8.50` (`L=4`, 913 leaves).
  - **HK Lemma 5.6 depth-3 unaffected rule (`UNAFF_D3 = True` in `ub_leaf_dp.py`):** Dissecting all 20 `std3 >= 8` leaves of `63653_2_3 L=3` showed `depth <= 2` summed to `0.00` — the entire `7.00–7.50` came from five depth-3 `9/10/11`-faces hanging off a depth-2 `10`-face hitting `CAPSTD`. Setting `ch*(f) <= 0` for depth-3 `9/10/11`-faces with no depth $\le 2$ neighbor in `{3, 5, 6, 9}` (where HK Lemma 5.6 avoids `e0` completely) closes **all 5 roots through `MAXL = 4`** (`0` leaves `>= 8` across 1,289 leaves):
    - `63653_11_12`: `d3_5.6 = 6.67` (`L=2,3`) → `7.33` (`L=4`)
    - `53935_3_4` & `53935_8_14`: `d3_5.6 = 3.50` (`L=2,3`) → `4.40` (`L=4`, down from `7.67`)
    - `53935_2_3`: `d3_5.6 = 2.00` (`L=2,3`) → `7.67` (`L=4`)
    - `63653_2_3`: `d3_5.6 = 7.33` (`L=2,3`, down from `8.50`) → `7.67` (`L=4`, `7.50` at `k=19` `epsL=1/2`).
  - **`636_3_4`:** At `R = 2`, `L = 0` has 0 leaves (24,311 nodes), `L = 1` has 749 leaves, `L = 2` has 11,242 leaves (`1:749, 2:10,493`). At `R = 3, L = 2`, all die (`185,297,542` nodes, 0 leaves in `calculations/cache/636_1_2_L2`).
- **Files:** `calculations/rooted/maxl_sweep.py`, `calculations/rooted/ub_leaf_dp.py`, `calculations/rooted/grow_root.cpp`, `calculations/r3_closure/grow_root_fast.cpp`, `calculations/ilp/run_two_open.py`
- **Done when:** (1) Extend the `MAXL = 3, 4` `d3_5.6` sweep to the remaining cached `nL = 2` roots, (2) verify whether the tighter HK 5.6 rule also drops `53935_2_3` / `63653_2_3` `L = 4` (`7.67`), and (3) prove a general discharging/structural lemma bounding patches with $\ge 3$ extra large faces touching the $R = 3$ zone so no finite `MAXL` cutoff is needed.

### `E2` — Radius claim ($R = 3$ sufficiency) not audited across all HK lemmas
- **Priority:** Blocker | **Status:** `PARTIAL`
- **Details:** `docs/affected_set.md` marks rows `7`, `9–15`, `17–71` as `medium (?)`. Only HK 3.11(1.i) and 3.13(i) have been edge-audited (`audits/radius_audit_311_313.md`, `docs/audit_v2_note.md`), leaving 11 open cases where local cycles need $\rho = 3$ (and beyond that rest on HK's large-face/non-local argument). Lemmas 3.8, 3.9, 3.13(ii), 2.8–2.15 remain unaudited.
- **Files:** `docs/affected_set.md`, `docs/audit_v2_note.md`, `audits/audit_v2.py`, `audits/radius_audit_311_313.md`, `calculations/r3_closure/r3_close.py`
- **Done when:** Every HK lemma instance used in §§2–5 has its exact dual-distance reach $\rho(f)$ mechanically audited and closed (or any $\rho > 3$ case handled explicitly).

### `E3` — $k \in \{14, 17, 18\}$ ILP closure, exact `epsL`, and $T_{14}$ exclusion
- **Priority:** Blocker | **Status:** `IN PROGRESS`
- **Details:**
  - **100% zero-`PSEUDO_M` closure across $k \in [14, 71]$ (`ilps_e2c.py` + `test_single_shift.py` + `export_eps_loc.py`):**
    - **`k = 15` and ALL `k >= 19`**: **0 survivors** (both STD and EX) with zero `PSEUDO_M` (`k = 19` closed via exact `(3)^7/5` single-shift inequality `4·x[(6,3,6)] + x[(3)^3/2] <= 4` from HK Lemma 3.14(2) + cubicity).
    - **`k = 14` ($T_{14}$ exclusion RESOLVED):** Verified across all 39 clusters that `c in T14` $\iff$ `2 not in exact_patch_usable_w(c)` (and `c in T15` $\iff$ `1 not in exact_patch_usable_w(c)`). Thus HK's exclusion of `(3,9,5^3,3)`, `(5,9,3,5^3)`, and `(5^3,3,9,3,5^3)` from $T_{14}$ comes purely from their own chain/ear detours creating a 16-cycle, making $T_{14}$ 100% sound for non-exempt clusters under Hypothesis $E$. Fixed a silent bug in `ilps_e2c.py` (`ub[e] == 0` guard) that had skipped 8 clusters as exempt candidates at $k = 14$; after fixing it, $k = 14$ (`USE_PSEUDO = False`) has **13 surviving entries** (max `2/3`: `(6,3,6)*v2`, `(6,3,6,5,3)*v4`).
    - **`k = 17` (`test_single_shift.py`, zero `PSEUDO_M`, exact `(5)` shift + cubicity/$\Pi_f$-maximality `D_k` + `(3,5)^7/3`/`(3,5)^8/3` sub-clusters + exact `g9_mode` split + interior-edge detection):**
      - STD: **`13.000 (+0.00)` CLOSED**;
      - EX: **71 surviving entries**, max `4/3` (`(3,5)^8/3*v0`, `(3,5^3)*v0`, `(6,3,6,5,3)*v0/v1`), `ear_only = 5`.
    - **`k = 18` (`test_single_shift.py`, zero `PSEUDO_M`):**
      - STD: **`13.667 (-0.33)` CLOSED**;
      - EX: **22 surviving entries**, max `2/3` (`(6,3,6,5,3)*v1`; interior `(6,3,6,5,3)*v0` is `8/15`), `ear_only = 2`.
  - **`eps_loc.json` regenerated (`calculations/ilp/export_eps_loc.py --jobs 12`):** now holds **106 zero-`PSEUDO_M` entries** (`13` at $k=14$, `71` at $k=17$, `22` at $k=18$, `0` at $k = 15$ and $k \ge 19$) with `"pseudo": false` (exact chain `locs`) and `ear_only` flags. Also closed the depth-2 `ear_only` soundness gap in `eps2.py` (`eps_run_d2`) and `ub_leaf_dp.py` (`r[0] == 12`).
  - **Impact on rooted sweeps (`maxl_sweep.py`, `d3_5.6`):** With zero-`PSEUDO_M` `eps_loc.json` + `eps_run_d2`:
    - `53935e_4_5` (`MAXL=5`): `4.90` at `epsL=1/6` (`6.07` even at global worst `epsL=4/3`), **0 leaves $\ge 8$**.
    - `63653_11_12` (`L=4`): **`6.67`** (closed); `53935_3_4` & `53935_8_14` (`L=4`): **`4.57`** (closed).
    - Open under zero-`PSEUDO_M` `eps_loc.json`: `63653_2_3` (`L=2`: `8.33`, `L=3`: `9.33`, `L=4`: `10.33` — leaf #4 has `[5, 3, 6]` with `e0` on `6`, matching `(6,3,6,6,3)*v0` at `eps = 1`) and `53935_2_3` (`L=4`: `9.10`).
  - **Open exempt-isolation nuance:** Regime II in `ilps_e2c.py` / `test_single_shift.py` still uses `w_eff` from `om_e` (assuming Lemma 3.4(2) disjointness between exempt $e$ and non-exempt $\mathfrak{S}_F$); under strict `w_eff = 0` isolation, $k \in \{19, 20, 21, 33, 34, 35\}$ have survivors (all driven by `(5^3,3,9,3,5^3)*0`), which connects directly to `E2`/`E5`.
- **Files:** `calculations/ilp/ilps_e2c.py`, `calculations/ilp/export_eps_loc.py`, `calculations/ilp/test_single_shift.py`, `calculations/ilp/check_pseudo_disjoint.py`, `calculations/rooted/eps_loc.json`, `calculations/rooted/eps2.py`, `calculations/rooted/ub_leaf_dp.py`, `docs/k14_check.md`
- **Done when:** (1) Tighten zero-`PSEUDO_M` $k = 17$ EX bounds (or refine `ub_leaf_dp` / rooted enumeration) so `63653_2_3` and `53935_2_3` and all surviving `(k, cluster, edge)` roots close $< 8$, and (2) verify whether `w_eff` (disjointness of exempt $e$ from non-exempt $\mathfrak{S}_F$ in $G - e_0$) holds or can be discharged per-edge.

### `E4` — Seed faces $f_a, f_b$ with $|f| \ge 6$ (`e0` on $\partial f$)
- **Priority:** High | **Status:** `OPEN`
- **Details:** The ILPs assume $e_0 \notin E(f)$. For seed faces $f_a, f_b$ sharing $e_0$, `docs/c0_density_note.md` (Claim F) showed that an $f$-free density bound cannot beat $1$ for $s \ge 10$ (extremal periodic boundary `(3,5,3,9)...`), so large seed faces cannot be dismissed by pure local density — they need an explicit charge/base-cycle lemma using the merged cycle $\partial(f_a \cup f_b)$ of length $|f_a| + |f_b| - 2$ in $G - e_0$, and 6-face seeds need their charge + inflow cap stated as an explicit lemma rather than an assertion.
- **Files:** `docs/c0_density_note.md`, `calculations/density/c0_unit.py`, `calculations/density/c0_cyc2.py`, `docs/affected_set.md`
- **Done when:** Explicit lemma + verification covering all seed face pairs $(|f_a|, |f_b|)$ including $|f_a|, |f_b| \ge 6$ and $10 \le |f_a| \le 33$ helper-neighbor counts.

### `E5` — Pseudo-vs-ordinary cluster interference beyond consecutive pairs
- **Priority:** High | **Status:** `PARTIAL`
- **Details:** `docs/item2_pseudo_vs_ordinary.md` closed consecutive pairs for $k = 17..30$ ($k = 17$ has zero margin: $13 = k - 4$), and `check_pseudo_disjoint.py` + `hk_pair_ext_missing.py` extend to $r_2 \ge 1$ and separating 3-cuts. Still open:
  - Big face $h$ adjacent to $g$ (9/10-face) but not to $f$, or touching via a separating triangle.
  - `(3)^4/3` = `(10,3,10)` in the pair model.
  - Three mutually interfering clusters.
  - $k > 30$ (where `hk_exact.py` stops at `EXACT_MAX_K = 30`).
- **Files:** `docs/item2_pseudo_vs_ordinary.md`, `calculations/ilp/check_pseudo_disjoint.py`, `calculations/geometry/hk_pair_ext_missing.py`, `calculations/geometry/ext4.py`
- **Done when:** All non-consecutive, `(10,3,10)`, triple-interference, and $k > 30$ cases are either excluded or included in the ILP without exceeding $k - 4$.

### `E6` — Unwritten HK steps & paper typos
- **Priority:** Medium | **Status:** `PARTIAL`
- **Details:** Several steps in Heckman–Krakovski (2013) are unwritten ("same arguments as 2.9, 2.10" in 3.13(i); (1.i) in 3.11; 3.12 "by inspection"; parts of 3.4; 2.15) or contain typos ($p_3^2$ in 2.9 Case 1; 3.13(i) $\underline{6}$ vs $\underline{3}$; missing $f' = f$ in (1.i)). Figure 2/3 tables and Lemma 5.4 have been verified in `HK_paper/`.
- **Files:** `HK_paper/erd_s_gy_rf_s_conjecture_for_cubic_planar_graphs.md`, `HK_paper/verify_lemma_5_4.py`, `HK_paper/fig2_table.py`, `HK_paper/fig3_table.py`
- **Done when:** Each unwritten HK step is mechanically verified on its minimal patch, and all paper errata are documented in `HK_paper/`.

### `E7` — Cap-hit prefixes in `grow_face` ($R = 3$, sizes $\le 13$) & joint large-face zone closure
- **Priority:** High | **Status:** `OPEN`
- **Details:** `grow_face.cpp` stops at face size 13 and had open cap-hit prefixes (noted in `blueprint/src/wip.tex`). Separately, bounding a zone $Z$ containing a large ($\ge 14$) face requires bounding the large face's degraded excess $\varepsilon(k)$ *jointly* with all other faces of $Z$ (the rooted `grow_root` + `ub_leaf_dp` pipeline).
- **Files:** `calculations/rooted/grow_face.cpp`, `calculations/rooted/runall_v4.py`, `blueprint/src/wip.tex`, `docs/affected_set.md`
- **Done when:** Zero cap-hit prefixes remain open, and every degraded-cluster root closes with $\text{charge}(Z) < 8$.

---

## 2. Proof Recording, Certificates & Reproducibility (`P1`–`P3`)

### `P1` — Export verifiable proof certificates (`certificates/`)
- **Priority:** High | **Status:** `OPEN`
- **Details:** Completed runs currently live only in gitignored local caches (`calculations/cache/636_1_2_L2.d/` has 17,270 chunk files for `185,297,542` nodes, `0` leaves, `pending = 0`). To record results as a publishable proof:
  - Export compact compressed split-tree manifests (`MANIFEST.tsv.gz`, ~150 KB) + standalone prefix-completeness & random spot-check verifier.
  - For small trees (e.g. `53935e_4_5`: 2,074 nodes at `MAXL = 2`, 63,926 at `MAXL = 4`), consider emitting explicit DRAT-style refutation witnesses (explicit dyadic cycles / 2-edge cuts).
  - For ILPs (`ilps_e2c.py`, `test_single_shift.py`), save exact rational LP dual / branch-and-bound certificates checkable without `scipy`.
- **Done when:** A self-contained `certificates/` directory + verifier script reproduces/checks every claimed computational closure from pinned code and `.spec` files.

### `P2` — Upgrade `run_two_open.py` *(CLOSED)*
- **Priority:** Medium | **Status:** `CLOSED`
- **Resolution:** Upgraded `calculations/ilp/run_two_open.py` to prefer `grow_root_fast`, run multi-core dynamic prefix splitting (`--jobs`, `--split`, `--tmo`, `--only`), score with `ub_leaf_dp`, and report live chunk progress + ETA via `tools/discord_progress.py`.

### `P3` — Independent cross-check of `grow_root_fast.cpp`
- **Priority:** Medium | **Status:** `OPEN`
- **Details:** To eliminate solver-bug risk, validate exact node-count and leaf-count parity between `grow_root_fast.cpp` and an independent implementation (e.g., `grow_sim.html` or a clean ~100-line Python reference) on `53935e_4_5` and a random sample of `636_3_4` prefixes.
- **Files:** `calculations/r3_closure/grow_root_fast.cpp`, `calculations/rooted/grow_sim.html`
- **Done when:** Automated differential test passes with 0 mismatches across representative roots and prefixes.

---

## 3. Lean 4 Formalization (`L1`–`L3`)

Full Lean details live in [`status.md`](status.md) and [`DavidNohejl/Erdos/EP64/Status.lean`](DavidNohejl/Erdos/EP64/Status.lean).

### `L1` — Remove `NoBalancedBridge` (`hBal`) via edge contraction
- **Priority:** High | **Status:** `OPEN`
- **Details:** Ducoffe–Dumitru (arXiv `2609.28594`, Lemma 2.1) proves every edge of a minimal counterexample lies on a cycle of length $2^k + 1$, ruling out bridges directly by contracting $uv$ and lifting a dyadic cycle. Formalizing edge contraction + cycle lifting removes `hBal` from `minimal_ce_no_cut_vertex`, `no_shared_exit`, `no_adjacent_ports`, and `minimal_counterexample_is_three_connected`.
- **Files:** `DavidNohejl/Erdos/EP64/CutVertex.lean`, `ThreeConnectivity.lean`, `status.md`
- **Done when:** Check Lemma 2.1 in the paper directly, formalize edge contraction + cycle lifting in Lean, and eliminate `hBal`.

### `L2` — Open two-cut hypotheses (`TSideRun`, `small_seed`, `unbalanced_chord`)
- **Priority:** High | **Status:** `OPEN`
- **Details:** `minimal_counterexample_is_three_connected` currently depends on the explicit hypothesis bundle `TwoCutReductionHypotheses` in `Status.lean` (`run` / `TSideRun`, `small_seed`, `unbalanced_chord`), which share the "short dyadic seed on one side while the other side is small" obstruction. Also verify that the last round of Lean edits (`ExistSeed.lean`, `Status.lean`, `GadgetImpossible.lean`, `ThreeConnectivity.lean`) compiles cleanly with `lake build`.
- **Files:** `DavidNohejl/Erdos/EP64/Status.lean`, `GadgetImpossible.lean`, `ExistSeed.lean`, `ChordResolution.lean`
- **Done when:** Either refute/confirm each hypothesis on small instances and close via a new reduction (or via the planar EdgeAvoidance route), and confirm `lake build` passes cleanly.

### `L3` — Planarity & HK discharging formalization gap
- **Priority:** Low | **Status:** `OPEN`
- **Details:** Planarity in Mathlib is currently thin and HK (2013) discharging is not yet formalized in Lean (`EdgeAvoidance.lean` sets up `PlanarCubicMap` and the conditional reduction).
- **Files:** `DavidNohejl/Erdos/EP64/EdgeAvoidance.lean`, `blueprint/src/edge_avoidance.tex`
- **Done when:** Keep the reduction modular and formalize certificate checkers (LP duals, small refutation trees) once `E1`–`E7` and `P1`–`P3` are settled.

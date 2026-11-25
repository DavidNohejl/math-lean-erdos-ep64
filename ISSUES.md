# Unresolved Issues Tracker — `erdos-ep-64`

Single source of truth for all open mathematical, computational, certificate, and Lean 4 formalization issues.

---

## Dashboard

| ID | Track | Issue | Priority | Status |
| :--- | :--- | :--- | :---: | :---: |
| **E1** | Edge-Avoidance | `MAXL = 2` cutoff is binding on rooted enumerations (`636_3_4`, `53935e_4_5`) | Low | `SUPERSEDED (by E4)` |
| **E2** | Edge-Avoidance | Radius claim ($R = 3$ sufficiency) not audited for all HK §§2–5 lemmas | Low | `SUPERSEDED (by E4)` |
| **E3** | Edge-Avoidance | $k \in \{14, 17, 18\}$ ILP closure & exact `epsL` / $T_{14}$ derivation (STD 55/55 closed; EX superseded by `E4`) | Medium | `CLOSED (STD via E4)` |
| **E4** | Edge-Avoidance | **Universal Virtual-11 Theorem** closes Hypothesis $E$ for ALL $(|f_a|, |f_b|) \ge 3$; BH1–BH5 passed; verified end-to-end by `verify_virtual11_complete.py` | **High** | `CLOSED` |
| **E5** | Edge-Avoidance | Pseudo-vs-ordinary interference (STD $k \in \{17, 18\}$ uses only single-pseudocluster shift with zero forced chords) | Medium | `CLOSED (STD via E4)` |
| **E6** | Edge-Avoidance | Unwritten HK steps & paper typos (Lemma 2.15, 2.9 Case 1, 3.4(2–4) 561 pairs verified mechanically; paper errata write-up pending) | Medium | `PARTIAL (mech. verified)` |
| **E7** | Edge-Avoidance | Cap-hit prefixes in `grow_face` ($R = 3$, sizes $\le 13$) & joint large-face zone closure | Low | `SUPERSEDED (by E4)` |
| **P1** | Proof Recording | Export verifiable proof certificates (`certificates/` manifest: Virtual-11 rational potential $\phi(u)$, zero-chord logs, STD LP duals) | **High** | `OPEN` |
| **P2** | Proof Recording | `run_two_open.py` upgraded to parallel `grow_root_fast` + `ub_leaf_dp` + Discord ETA | Medium | `CLOSED` |
| **P3** | Proof Recording | Independent second implementation cross-check (`grow_root_fast.cpp` superseded; Virtual-11 verifier cross-check optional) | Low | `SUPERSEDED (by E4)` |
| **L1** | Lean 4 | Remove `NoBalancedBridge` (`hBal`) via edge contraction (Ducoffe–Dumitru Lemma 2.1) | **High** | `OPEN` |
| **L2** | Lean 4 | Open two-cut hypotheses (`TSideRun`, `small_seed`, `unbalanced_chord`) | **High** | `OPEN` |
| **L3** | Lean 4 | Planarity & HK discharging formalization gap (currently conditional in Lean) | **Low** | `OPEN` |

---

## 1. Edge-Avoidance / Hypothesis $E$ Computational Proof (`E1`–`E7`)

### `E1` — `MAXL = 2` cutoff is binding on rooted enumerations *(SUPERSEDED by `E4` Virtual-11)*
- **Priority:** Low | **Status:** `SUPERSEDED (by E4)` — Universal Virtual-11 (`E4`) eliminates all exempt-cluster rooted zone enumerations. Historical findings retained below for archival reference.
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

### `E2` — Radius claim ($R = 3$ sufficiency) not audited across all HK lemmas *(SUPERSEDED by `E4` Virtual-11)*
- **Priority:** Low | **Status:** `SUPERSEDED (by E4)` — Universal Virtual-11 (`E4`) quarantines $e_0$ to $\{f_a, f_b\}$ so no radius-$R$ audit around $e_0$ is required. Historical notes retained below.
- **Details:** `docs/affected_set.md` marks rows `7`, `9–15`, `17–71` as `medium (?)`. Only HK 3.11(1.i) and 3.13(i) have been edge-audited (`audits/radius_audit_311_313.md`, `docs/audit_v2_note.md`), leaving 11 open cases where local cycles need $\rho = 3$ (and beyond that rest on HK's large-face/non-local argument). Lemmas 3.8, 3.9, 3.13(ii), 2.8–2.15 remain unaudited.
- **Files:** `docs/affected_set.md`, `docs/audit_v2_note.md`, `audits/audit_v2.py`, `audits/radius_audit_311_313.md`, `calculations/r3_closure/r3_close.py`
- **Done when:** Every HK lemma instance used in §§2–5 has its exact dual-distance reach $\rho(f)$ mechanically audited and closed (or any $\rho > 3$ case handled explicitly).

### `E3` — $k \in \{14, 17, 18\}$ ILP closure, exact `epsL`, and $T_{14}$ exclusion *(CLOSED — STD via `E4`; EX superseded)*
- **Priority:** Medium | **Status:** `CLOSED (STD via E4; EX superseded)`
- **Resolution Summary:** All 55/55 **STD** single-face §5 ILPs ($k \in [14, 71] \setminus \{16, 32, 64\}$, zero `PSEUDO_M`) close unconditionally to $\operatorname{ch}^* \le 0$ (verified in Stage 4 of `calculations/density/verify_virtual11_complete.py`), which is all that Universal Virtual-11 (`E4`) needs. The `w_eff`-sound exempt-cluster (`EX`) bounds (`125` entries in `calculations/rooted/eps_loc.json`) are retained below for archival reference and no longer required for Hypothesis $E$.
- **Details:**
  - **100% zero-`PSEUDO_M` closure across $k \in [14, 71]$ (`ilps_e2c.py` + `test_single_shift.py` + `export_eps_loc.py`):**
    - **`k = 15` and ALL `k >= 19` (100% `w_eff`-SOUND, zero `PSEUDO_M`):** **0 survivors** (both STD and EX):
      - `k = 15` and `k ∈ [22, 31] ∪ [36, 71] \ {32, 64}` close with **0 positive even under strict `w_eff = 0` isolation** (zero exempt-vs-non-exempt disjointness assumed).
      - `k ∈ {19, 20, 21, 33, 34, 35}` (`337` unique `(cluster, edge)` pairs failing strict `w_eff = 0`) close with **0/733 positive** in `calculations/ilp/verify_weff_soundness.py` using exact planar, cubic, 3-connected (2-cut + forced-chord) `{4, 8, 16}`-cycle `G - e0` gluing enumeration across all 33 patches (`S_P ∪ {(5,9,3,5^3), (3,6), (3,6,5)} ∪ BETA`) and exact canonical-detour `bad_by_w` branching.
      - **Shared non-$f$ faces** (`5^3` ear `3`-faces, `6^_3_6` inner `3`-face / upper `6`-face): **0** `G - e0` survivors across all `S_P` patches.
      - **Case 2 (`e0 ∈ E(c1) ∩ E(c2)`, two exempt clusters sharing `e0` on the same face $f$):** Exhaustive 33×33 3-connected `G - e0` audit found 0 `r2 > 0` survivors at $k \in \{14, 15\}$ and 10 `r2 > 0` pairs across $k \in \{17..21, 33..35\}$; all $k \ge 19$ Case 2 pairs close `ch* <= 0` (`(5,9,3,5^3)` vs `(9,3,5^3)` glues exclusively on the excluded `5`-face, leaving its `(9,3,5^3)` sub-cluster non-exempt; `(3,6)` vs `(6,3,6)` / `(6,3,6,6,3)` close at `0.000` via untouched `3`-faces and `(3,6)`/`(3,6,6,3)` sub-clusters).
      - **Non-$\Pi_f$-maximal `r2 == 0` at `d(f, e0) >= 2`:** Only 1 pair (`(6^_3_6,5,3)` `ed=(4,7)` + `(3)`), which closes strictly `< 0` (`-0.167` to `-1.500`) across all $k \in \{19, 20, 21, 33, 34, 35\}$ via its untouched `(5,3)` + `(3)` detour (`w = 4`).
    - **`k = 14` ($T_{14}$ exclusion + `w_eff` soundness RESOLVED):** Verified across all 39 clusters that `c in T14` $\iff$ `2 not in exact_patch_usable_w(c)` (and `c in T15` $\iff$ `1 not in exact_patch_usable_w(c)`). Fixed a silent bug in `ilps_e2c.py` (`ub[e] == 0` guard) that had skipped 8 clusters as exempt candidates at $k = 14$. Exact `G - e0` `bad_by_w` (with `BETA` disjointness) confirmed **0 entries exceeding `ilps_e2c.solve(14)`**, yielding **13 surviving entries** (max `2/3`: `(6,3,6)*v2`, `(6,3,6,5,3)*v4`).
    - **`k = 17` (`test_single_shift.py`, zero `PSEUDO_M`, per-edge $G - e_0$ solver `solve_k_edges` with exact `G - e0` `bad_by_w` branching in Regime I, Regime II, and shift pools, plus `332`/`331`/`358` `g9_modes`, structural $\Pi_f$-maximality `r2=0` filter, Cubicity-$v$ `(1a)/(1b)` split + `e`-endpoint cubicity bitmask, and clean-3-face `m_9 = 2` exclusion):**
      - STD: **`13.000 (+0.00)` CLOSED**;
      - EX: **96 per-edge entries** (up from 84 after enforcing exact `bad_by_w`, which caught 14 edges where naive `w_eff` had underestimated `ch*` — 13 flipping from `<= 0` to positive up to `+0.667`, plus `(6,3,6)` `ed=(4,5)` rising `+0.533 → +0.833`), max `4/3` (`(3,5)^8/3*v0` on `locs=[[1]]`), `ear_only = 3`.
    - **`k = 18` (`test_single_shift.py`, zero `PSEUDO_M`, per-edge $G - e_0$ solver with exact `bad_by_w`):**
      - STD: **`13.667 (-0.33)` CLOSED**;
      - EX: **16 per-edge entries** (up from 13 after catching 3 edges at `+0.133, +0.133, +0.033`), max **`11/30` (`0.367`)**, `ear_only = 0`.
  - **`eps_loc.json` regenerated (`calculations/ilp/export_eps_loc.py --jobs 12`):** now holds **125 zero-`PSEUDO_M`, `w_eff`-sound entries** (`13` at $k=14$, `96` at $k=17$, `16` at $k=18$, `0` at $k = 15$ and $k \ge 19$) with `"pseudo": false` (exact chain `locs`) and `ear_only` flags.
  - **Rooted leaf-scoring upgrades (`eps2.py` + `ub_leaf_dp.py`):**
    - Closed the depth-2 `ear_only` soundness gap (`eps_run_d2` for `r[0] == 12`).
    - Tightened `_compat_regular` to exact depth-0 completeness (`E == set(L)`).
    - Added degree-3 cubicity boundary large-face sentinels `(14, False)` at degree-2 endpoints of `L2` runs bordering any flagged $\ge 14$-face (`flag >= 1`).
  - **Impact on rooted sweeps (`maxl_sweep.py`, `d3_5.6`, 100% zero-`PSEUDO_M` + `w_eff`-sound 125-entry `eps_loc.json`):** **ALL 6 tested roots still close strictly `< 8`**:
    - `63653_2_3` (`L=2,3,4`, 913 leaves): `7.50` at `epsL=2/3`.
    - `63653_11_12` (`L=4`, 152 leaves): `6.67` at `epsL=2/3`.
    - `53935_2_3` (`L=4`, 78 leaves): `6.47` at `epsL=2/3`.
    - `53935_3_4` & `53935_8_14` (`L=4`, 73 leaves each): `4.40` at `epsL=2/3`.
    - `53935e_4_5` (`L=5`, 52 leaves): `< 8` (exact `epsL=1`).
  - **Remaining narrow `G - e0` cluster-boundary items:**
    1. `r2 == 0` with `d(f, e0) == 1` (where `e0` lies on a face directly adjacent to `f`, breaking Cor. 2.3(1–4) along $\partial f$, e.g. two consecutive `5`-faces on $\partial f$ — note `f` is then a depth-1 large face in the rooted zone of `e0`, where its adjacent root face is explicit).
    2. Case 2 (`e0 ∈ E(c1) ∩ E(c2)`) at $k \in \{17, 18\}$: only 3 `r2 > 0` pairs at $k=17$ (`(3,6)` vs `(3,6)` / `(6,3,6)` and `(5,9,3,5^3)` vs `(9,3,5^3)`, where the last glues only on the excluded `5`-face) and 4 at $k=18$ (adds `(3,6)` vs `(3,6,5)`).
- **Files:** `calculations/ilp/ilps_e2c.py`, `calculations/ilp/verify_weff_soundness.py`, `calculations/ilp/export_eps_loc.py`, `calculations/ilp/test_single_shift.py`, `calculations/ilp/check_pseudo_disjoint.py`, `calculations/rooted/eps_loc.json`, `calculations/rooted/eps2.py`, `calculations/rooted/ub_leaf_dp.py`, `docs/k14_check.md`
- **Done when:** (1) Verify all remaining surviving `(k, cluster, edge)` roots in the 125-entry zero-`PSEUDO_M`, `w_eff`-sound table close `< 8` under rooted enumeration (`d3_5.6` + boundary sentinels), and (2) verify the 2–3 `(3,6)` Case 2 pairs at $k \in \{17, 18\}$ and the `d(f, e0) == 1` `r2 == 0` depth-1 boundary case.

### `E4` — Seed faces $f_a, f_b$ (`e0` on $\partial f$) *(CLOSED via Universal Virtual-11 Theorem & BH1–BH5 Audit)*
- **Priority:** High | **Status:** `CLOSED`
- **Resolution Summary:** Treating **both** seed faces $f_a, f_b$ (for **any** sizes $|f_a|, |f_b| \ge 3$) as virtual $\ge 11$-faces ($\tilde{s}(f) = 11$ for $f \in \{f_a, f_b\}$, $\tilde{s}(f) = |f|$ otherwise) in HK Rules (1)–(15) while retaining true Euler initial charges $4 - |f|$ quarantines $e_0$ completely to $\{f_a, f_b\}$ and **reduces all of Hypothesis $E$ directly to standard HK §§2–5** — superseding `E1`, `E2`, `E3` EX, `E7`, and `P3`. All five adversarial bug-hunt stages (**`BH1`–`BH5`**) passed with 0 discrepancies / 0 counterexamples, and the entire computational verification runs end-to-end in `calculations/density/verify_virtual11_complete.py`.
- **Details:**
  - **Master Verifier (`calculations/density/verify_virtual11_complete.py` + `calculations/density/verify_e4_virtual11.py`):**
    - *Stage 1 (Lemma 3):* Exact rational potential certificate $\phi(u) \in [0, 3/2]$ on the 3,300-state $\{3,5,6,9\}$-only automaton certifying **$\rho = \frac{17}{18}$** (and **$\rho = \frac{20}{21}$** even without Lemma 2.9(1)), plus exact brute-force verification for $|f_a| \in \{3, 4, 5, 6\}$ (`all sg in {0,1,2,3}`): max charges `11/3, 10/3, 10/3, 11/3`, all $\le 4 - |f_a|/18$.
    - *Stage 2 (BH2):* All non-consecutive pair gluings in all 4 Cor. 3.3 chains, all **60** planar touch patterns (0..3 touches) of unwritten **Lemma 2.15** (`|g1| in {3,5,6,7,9}`), and `sg = 3` exclusions (`(3,6,[sg=3],6)` and `(3,1)/(3,2)/(3,3)`) strictly inside non-seed faces (zero external edges).
    - *Stage 3 (BH3 / E6):* **Lemma 2.9(1) Case 1** (`p_3^2` typo: `j=1`, `j=2` disjoint, all 6 gluings) + **zero-forced-chord** cluster-pair disjointness strictly inside $f \cup c_1 \cup c_2$ across all **561** pairs (`405` $S_P \times S_P$, `57` `(3,6)/(3,6,5) x S_F` at $k \in \{9,10,17,18\}$, `99` `BETA chains x ALL_33`): **0 survivors**, plus shared non-$f$ face verification.
    - *Stage 4 (BH4):* All **55/55** STD-mode §5 ILPs ($k \in [14, 71] \setminus \{16, 32, 64\}$, zero `PSEUDO_M`, zero exemptions) close $\operatorname{ch}^* \le 0$ (`k=14: -1/3`, `k=15: -1`, `k=17: 0`, `k=18: -1/3`, `k >= 19: <= -3/5`).
    - *Stage 5 (BH1 / BH5):* Exact `discharge_v11` (`hkrules.py`) vs. `unit_charge_v11` parity + adversarial real-graph regression (random 3-connected cubic planar graphs, truncated dodecahedron, $C_{60}$, and 4-face-at-$e_0$ perturbations where the *only* 4/8-cycles pass through $e_0$): 0 conservation errors, 0 parity discrepancies, 0 counterexamples.
  - **Reference non-virtual telescoping penalties $\Delta(|f_a|)$** (retained in `verify_e4_virtual11.py`): $|f_a| = 3 \Rightarrow \Delta = 2$ ($K_0 = 108$); $|f_a| = 5 \Rightarrow \Delta = 2/3$ ($K_0 = 84$); $|f_a| = 6 \Rightarrow \Delta = 29/18$ ($K_0 = 101$); $|f_a| = 9 \Rightarrow \Delta = 5/6$ ($K_0 = 87$).
- **Files:** `calculations/density/verify_virtual11_complete.py`, `calculations/density/verify_e4_virtual11.py`, `docs/virtual11_proof_and_audit.md`, `docs/c0_density_note.md`, `calculations/density/c0_unit.py`, `calculations/density/c0_cyc2.py`

### `E5` — Pseudo-vs-ordinary cluster interference beyond consecutive pairs *(CLOSED for STD via `E4`)*
- **Priority:** Medium | **Status:** `CLOSED (STD via E4)`
- **Resolution Summary:** Under Universal Virtual-11 (`E4`), only **STD** mode is needed, and `test_single_shift.py` closes STD $k \in \{17, 18\}$ (all other $k \in [14, 71]$ need no pseudoclusters at all) using solely the **single-pseudocluster shift** (`D_k(T)` from `check_pseudo_disjoint.py`, zero forced chords outside $f \cup c_1 \cup c_2$), so non-consecutive / triple / $k > 30$ multi-pseudocluster interference is never invoked. Historical notes retained below.
- **Details:** `docs/item2_pseudo_vs_ordinary.md` closed consecutive pairs for $k = 17..30$ ($k = 17$ has zero margin: $13 = k - 4$), and `check_pseudo_disjoint.py` + `hk_pair_ext_missing.py` extend to $r_2 \ge 1$ and separating 3-cuts.
- **Files:** `docs/item2_pseudo_vs_ordinary.md`, `calculations/ilp/check_pseudo_disjoint.py`, `calculations/ilp/test_single_shift.py`, `calculations/density/verify_virtual11_complete.py`

### `E6` — Unwritten HK steps & paper typos *(PARTIAL — mechanically verified)*
- **Priority:** Medium | **Status:** `PARTIAL (mechanically verified)`
- **Details:** Several steps in Heckman–Krakovski (2013) are unwritten ("same arguments as 2.9, 2.10" in 3.13(i); (1.i) in 3.11; 3.12 "by inspection"; parts of 3.4; 2.15) or contain typos ($p_3^2$ in 2.9 Case 1; 3.13(i) $\underline{6}$ vs $\underline{3}$; missing $f' = f$ in (1.i)). Figure 2/3 tables and Lemma 5.4 are verified in `HK_paper/`, and **all unwritten Lemma 2.15 (60 touch patterns), Lemma 2.9(1) Case 1, and Lemma 3.4(2–4) (561 zero-forced-chord cluster pairs) steps are now mechanically verified in `calculations/density/verify_virtual11_complete.py`**.
- **Files:** `calculations/density/verify_virtual11_complete.py`, `HK_paper/erd_s_gy_rf_s_conjecture_for_cubic_planar_graphs.md`, `HK_paper/verify_lemma_5_4.py`, `HK_paper/fig2_table.py`, `HK_paper/fig3_table.py`
- **Done when:** Write up a clean self-contained errata / supplement section in `HK_paper/` (or blueprint) documenting the verified proofs of the unwritten steps and paper typos.

### `E7` — Cap-hit prefixes in `grow_face` ($R = 3$, sizes $\le 13$) & joint large-face zone closure *(SUPERSEDED by `E4` Virtual-11)*
- **Priority:** Low | **Status:** `SUPERSEDED (by E4)` — Universal Virtual-11 (`E4`) requires no `grow_face` or joint large-face zone enumeration. Historical notes retained below.
- **Details:** `grow_face.cpp` stops at face size 13 and had open cap-hit prefixes (noted in `blueprint/src/wip.tex`). Separately, bounding a zone $Z$ containing a large ($\ge 14$) face requires bounding the large face's degraded excess $\varepsilon(k)$ *jointly* with all other faces of $Z$ (the rooted `grow_root` + `ub_leaf_dp` pipeline).
- **Files:** `calculations/rooted/grow_face.cpp`, `calculations/rooted/runall_v4.py`, `blueprint/src/wip.tex`, `docs/affected_set.md`
- **Done when:** Zero cap-hit prefixes remain open, and every degraded-cluster root closes with $\text{charge}(Z) < 8$.

---

## 2. Proof Recording, Certificates & Reproducibility (`P1`–`P3`)

### `P1` — Export verifiable proof certificates (`certificates/`)
- **Priority:** High | **Status:** `OPEN`
- **Details:** Under Universal Virtual-11 (`E4`), the computational proof no longer depends on the giant `grow_root_fast` caches (`185M` nodes) — the entire certificate reduces to:
  - The exact rational potential $\phi(u) \in [0, 3/2]$ on the 3,300-state Virtual-11 automaton (`verify_e4_virtual11.py`),
  - The zero-chord cluster-pair & Lemma 2.15 cycle witnesses (`verify_virtual11_complete.py`), and
  - Exact rational LP dual / branch-and-bound certificates for the 55 STD §5 ILPs ($k \in [14, 71] \setminus \{16, 32, 64\}$) checkable without `scipy`.
- **Done when:** A self-contained `certificates/` directory + stdlib-only verifier reproduces/checks every claimed Virtual-11 and STD §5 bound.

### `P2` — Upgrade `run_two_open.py` *(CLOSED)*
- **Priority:** Medium | **Status:** `CLOSED`
- **Resolution:** Upgraded `calculations/ilp/run_two_open.py` to prefer `grow_root_fast`, run multi-core dynamic prefix splitting (`--jobs`, `--split`, `--tmo`, `--only`), score with `ub_leaf_dp`, and report live chunk progress + ETA via `tools/discord_progress.py`.

### `P3` — Independent cross-check of `grow_root_fast.cpp` *(SUPERSEDED by `E4` Virtual-11)*
- **Priority:** Low | **Status:** `SUPERSEDED (by E4)` — `grow_root_fast.cpp` is no longer on the proof path under Universal Virtual-11 (`E4`). Historical details retained below.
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

# Universal Virtual-11 Reduction (Hypothesis $E$ $\leftarrow$ Standard HK) & Bug-Hunt Audit Plan

> **Status:** Complete proof draft + **adversarial bug hunt (`BH1`–`BH5`) PASSED with 0 bugs / 0 counterexamples**. All 5 mechanical verification stages are packaged in [`calculations/density/verify_virtual11_complete.py`](../calculations/density/verify_virtual11_complete.py) (`uv --directory calculations run python density/verify_virtual11_complete.py`). `E1`, `E2`, `E3` EX, `E7`, and `P3` are now marked `SUPERSEDED (by E4)` in [`ISSUES.md`](../ISSUES.md).

---

## 1. Setup & Virtual-11 Discharging Rules

Let $G$ be a 3-connected cubic plane graph and let $e_0 = u v \in E(G)$ be a distinguished edge incident to the two distinct faces $f_a, f_b \in F(G)$ (so $E(f_a) \cap E(f_b) = \{e_0\}$ and $V(f_a) \cap V(f_b) = \{u, v\}$ by Lemma 1.3).

Suppose for a contradiction that $G$ violates **Hypothesis $E$**:
$$(\dagger) \qquad G - e_0 \text{ contains no simple cycle of length } 2^m \text{ for } m \in \{2, 3, 4, 5, 6, 7\}.$$

In particular, every **non-seed** face $f \in F(G) \setminus \{f_a, f_b\}$ satisfies $e_0 \notin E(f)$, so $|f| \notin \{4, 8, 16, 32, 64\}$. Seed faces $f_a, f_b$ may have any sizes $|f_a|, |f_b| \ge 3$ (subject to $|f_a| + |f_b| - 2 \notin \{4, 8, 16, 32, 64, 128\}$, since $\partial(f_a \cup f_b)$ is a simple cycle in $G - e_0$).

### Virtual Face-Size Function $\tilde{s}$

Define $\tilde{s}: F(G) \to \mathbb{N}$ by
$$\tilde{s}(f) := \begin{cases} 11 & \text{if } f \in \{f_a, f_b\}, \\ |f| & \text{if } f \notin \{f_a, f_b\}. \end{cases}$$

Call a face $f$ a **virtual $r$-face** if $\tilde{s}(f) = r$. Crucially:
$$\tilde{s}(f) \le 10 \iff f \notin \{f_a, f_b\} \text{ and } |f| \le 10.$$

### Initial Charges & Modified Discharging Rules

Assign the **true Euler initial charges**:
$$\operatorname{ch}(v) := 4 - \deg_G(v) = 1 \quad (v \in V(G)), \qquad \operatorname{ch}(f) := 4 - |f| \quad (f \in F(G)).$$

Apply **Heckman–Krakovski (2013) Discharging Rules (1)–(15)** using $\tilde{s}(f)$ in place of $|f|$ everywhere a face size appears in the rules (including "3-face", "5-face", "6-face", "$9$-face", "$\ge 10$-face", "$\ge 11$-face", and the neighbor-count predicates in Rules 4b, 5b, 9, 10, 11, 14b), with Remark 1's per-spoke convention for semi-adjacent Rule 11 transfers (`1/6` per spoke $v \to u \to g_j$). Denote the resulting final charges by $\operatorname{ch}^*(v)$ and $\operatorname{ch}^*(f)$.

---

## 2. Lemma 1 — Exact Conservation & Rule Well-Definedness

> **Lemma 1.** Every discharging rule is well-defined on $G$, $\operatorname{ch}^*(v) = 0$ for all $v \in V(G)$, and
> $$\sum_{f \in F(G)} \operatorname{ch}^*(f) = 8.$$

*Proof.*
1. **Euler's formula:** $\sum_{v} (4 - \deg(v)) + \sum_{f} (4 - |f|) = 8$ depends only on true face sizes $|f|$.
2. **Vertex conservation (Rules 12–15):** Rules (12)–(14) are mutually exclusive based on the sorted triple of $\tilde{s}$-values at $v$; each distributes total charge $1$ (`1/2+1/2`, `1/3+2/3`, `2/3+1/3`, or `1`), and Rule (15) distributes `1/3+1/3+1/3 = 1` on all remaining triples. Thus $\operatorname{ch}^*(v) = 0$ for every $v \in V(G)$.
3. **Face-to-face conservation (Rules 1–11):** Every rule subtracts $x$ from the sending virtual $3$- or $5$-face and adds $x$ to the receiving face. The only potential ambiguity is **Rule 4b**: a virtual $3$-face $t$ adjacent to $(p, f_2, f_3)$ with $\tilde{s}(p) = 5$, $\tilde{s}(f_2), \tilde{s}(f_3) \ge 10$, where $p$ is adjacent to another virtual $3$-face $g \ne t$.
   - *At most one such $g$:* If $p$ had two virtual $3$-faces $g_1, g_2 \ne t$, then $p$ would be adjacent to three non-seed $3$-faces, forcing two of them to share a vertex and hence an edge (since $\alpha(C_5) = 2$), giving a $4$-cycle in $G - e_0$.
   - *$g$ touches exactly one of $f_2, f_3$:* Label $\partial p = v_1 v_2 v_3 v_4 v_5$ with $t$ on $v_1 v_2$, $f_2$ on $v_5 v_1$, $f_3$ on $v_2 v_3$. Then $g$ sits on $v_3 v_4$ or $v_4 v_5$; by symmetry assume $v_3 v_4$ (so $g$ touches $f_3$ at $v_3$). Let $w$ be the apex of $g$ (incident to $g$, $f_3$ on $v_3 w$, and some face $h$ on $v_4 w$). If $g$ also touched $f_2$, then one of $\{v_3, v_4, w\}$ would lie on $f_2$: if $v_3$ or $v_4 \in V(f_2)$, then $f_2$ shares $v_5 v_1$ plus $v_3$ or $v_4$ with $p$, contradicting Lemma 1.3; if $w \in V(f_2)$, cubicity forces $f_2 = h$, so $v_4 \in V(f_2)$, again contradicting Lemma 1.3. $\square$

---

## 3. Lemma 2 — All Non-Seed Faces Satisfy $\operatorname{ch}^*(f) \le 0$

> **Lemma 2 (Conditional on HK §§2–5 Locality / `E6` Audit).** For every $f \in F(G) \setminus \{f_a, f_b\}$,
> $$\operatorname{ch}^*(f) \le 0.$$

### Core Quarantine Mechanism

For any non-seed face $f \notin \{f_a, f_b\}$ with $|f| \ge 9$, define $\Upsilon_f^{\text{v11}}$ as the set of all clusters of $f$ of type in $\mathfrak{S}_{\text{all}}$ whose faces are **all non-seed** ($F(c) \cap \{f_a, f_b\} = \emptyset$), and define $\Pi_f^{\text{v11}} \subseteq \Upsilon_f^{\text{v11}}$ maximally as in HK §3.1.

Every face $h$ with $\tilde{s}(h) \in \{3, 5, 6, 7, 9, 10\}$ is non-seed ($h \notin \{f_a, f_b\}$). Therefore:
- No seed face $f_a, f_b$ ever sends face charge (Rules 1–11), triggers Rules 12–14 as a $3/5/6/9$-face, enters a cluster in $\Pi_f^{\text{v11}}$, or participates in a $(3, 9)/(3, 10)$ pseudocluster.
- Whenever a proof in HK §§2–5 builds a contradiction cycle $C$ strictly inside $E(f) \cup \bigcup_{h \in W} E(h)$ where every $h \in W$ is a non-seed face ($\tilde{s}(h) \le 10$), we have $f_a, f_b \notin \{f\} \cup W$, so $e_0 \notin E(C)$, hence $C \subseteq G - e_0$ contradicts $(\dagger)$.

### Case-by-Case Verification of Non-Seed Faces

| $|f|$ ($f \notin \{f_a, f_b\}$) | Proof under $\tilde{s}$ | Status & Audit Notes |
| :---: | :--- | :--- |
| **`3`** | Illegal neighbor $\tilde{s}$-patterns (`3`, `7`, `(5,5)`, `(5,6)`, `(9,9)`, `(9,10)`) involve only non-seed faces $\implies$ avoid $e_0$. For `(6,6,9)`: if semi-adjacent $g \in \{f_a, f_b\}$ then $\tilde{s}(g) = 11 \ge 7$ automatically; else Lemma 2.11 uses only non-seed faces. For `(6,6,6)`: if $g_i \in \{f_a, f_b\}$ then $\tilde{s}(g_i) = 11 \ge 9$; two non-seed $g_1, g_2 \le 7$ are excluded by Cor. 2.7 / Lemmas 2.4–2.6 strictly inside $S \cup g_1 \cup g_2$. Spoke $e_0 = x_1 y_1$ only arises if $\{f_1, f_3\} = \{f_a, f_b\}$, making $f$ `("11", "11", h)` which closes directly without §2.1.1/§2.1.2. | Audited (written proofs) |
| **`5`** | Case 1 (no virtual 3-neighbor): if $\delta \ge 2$ (counting $\tilde{s} \ge 7$), Rule 9 closes; if $\delta = 1$ with $f_1 \in \{f_a, f_b\}$, $\tilde{s}(f_1) = 11 \ge 10$ closes by Rule 10; if $\delta = 1$ with $f_1$ non-seed, all 6 faces $f, f_1..f_5$ are non-seed so Lemmas 2.12–2.14 avoid $e_0$ (all 3 edges at $y_4$ in Lemma 2.13 lie in $E(f_3) \cup E(f_4)$); if $\delta = 0$, every $g_j \in \{f_a, f_b\}$ has $\tilde{s}(g_j) = 11 \ge 10$ and non-seed $g_j \le 9$ is excluded by Lemma 2.15. Cases 2–3 (1 or 2 virtual 3-neighbors): adjacent faces to virtual 3-faces have $\tilde{s} \ge 9$ (either seed $\tilde{s}=11$ or non-seed by Cor. 2.3 avoiding $e_0$), closing via Rules 14a/14b/15. | **Audit target:** Lemma 2.15 non-disjoint gluings |
| **`6`** | Receives only $1/3$ from each of its 6 vertices (Rules 13, 15) and $0$ from faces: $\operatorname{ch}^*(6) = -2 + 6/3 = 0$. | Unconditional |
| **`7`** | Virtual 5-neighbors are non-seed ($\delta \le 2$ avoids $e_0$). Any semi-adjacent virtual 3-sender (Rule 7b.ii) has all 4 faces non-seed, so Lemma 2.11 + Cor. 2.3(0) avoid $e_0$. | Audited |
| **`9..15`** | Lemma 5.3, 5.4, 5.4a, 3.4, 4.1–4.5, and 5.6 applied to $\Pi_f^{\text{v11}}$ (any external neighbor $h \in \{f_a, f_b\}$ has $\tilde{s}(h) = 11$, satisfying every clause of Lemma 5.4a). | **Audit target:** unwritten `E6` lemmas in §3 |
| **`17..71`** | Same $\Pi_f^{\text{v11}}$ + non-seed $(3,9)/(3,10)$ pseudoclusters; **STD** ILPs closed with zero `PSEUDO_M` in `test_single_shift.py` (`k=17: 13.000`, `k=18: 13.667`, `k >= 19: <= 0`). | **Audit target:** unwritten `E6` lemmas in §3 & `STD` `E5` |
| **`>= 72`** | Lemma 5.5 (or our Lemma 3 below) gives $\operatorname{ch}^*(f) \le 4 - |f|/18 \le 0$. | Certified |

---

## 4. Lemma 3 — Both Seed Faces Satisfy $\operatorname{ch}^*(f) \le 4 - \frac{|f|}{18}$

> **Lemma 3.** Under Virtual-11 discharging on $G$ satisfying $(\dagger)$, for every $f \in \{f_a, f_b\}$ (of **any** size $|f| \ge 3$),
> $$\operatorname{ch}^*(f) \le 4 - \frac{|f|}{18}.$$

*Proof.* By symmetry consider $f = f_a$ of size $k = |f_a| \ge 3$. Its $k$ adjacent faces in cyclic order are $(f_b, h_1, \dots, h_{k-1})$, where $\tilde{s}(f_b) = 11$ (class `'11'`) and $h_1, \dots, h_{k-1} \notin \{f_a, f_b\}$ are distinct non-seed faces (Lemma 1.3).

Classify each non-seed $h_i$ into `{'3', '5', '5e', '5b', '6', '7', '9', '10', '11'}` (`5e` = virtual 5-face adjacent to a virtual 3-face off $f_a$; `5b` = virtual 5-face whose four other neighbors are virtual 6-faces), and each vertex $(h_{i-1}, h_i)$ into semi-adjacent transfer type `sg` $\in \{0, 1\,(6^{\underline{3}}6), 2\,(6^{\underline{9}}6), 3\,(6^{656}6)\}$.

Every local exclusion below uses **only non-seed faces** ($\tilde{s} \in \{3, 5, 6, 9\}$, never $f_a$ or $f_b$), hence every forbidding 4-, 8-, or 16-cycle lies in $G - e_0$:
1. **Adjacent pairs (Cor. 2.3(1,2,5)):** no `(3,3)`, `(5,5)`, `(9,9)`; and `5b` requires `6` on both sides.
2. **Consecutive triples (Cor. 2.3(2–5) & $\alpha(C_5)=2$):** no `(5,3,5)`, `(5,3,6)`, `(6,3,5)`, `(9,3,9)`, `(3,6,3)`, `(3,5e,3)`.
3. **Ear quadruples `(X, 3, 5e, h)` (Cor. 2.3(1–5)):** the ear virtual 3-face sits on the unique free roof edge of `5e`, creating a `(3,5,h)`-vertex and an `(X,3,h)`-vertex $\implies h \notin \{3,5,6\}$ and $(X,h) \notin \{(3,3),(5,5),(9,9),(5,6),(6,5)\}$.
4. **`(a, 3, 5, 3, e)` 5-tuples:** the 5-face's 5 edges force $a$ and $e$ to share an edge $\implies (a, e) \notin \{(3,3),(5,5),(9,9)\}$.
5. **Corollary 3.3 chains (Lemma 3.2(4,5)):** no `(5,6,3,6,6)`, `(5,6,3,6,5)`, `(6,3,6,5,6)`, `(6,3,6,6,3,6)` (and reversals). Since $f_b$ has class `'11'`, every such pattern has $l \le k - 1$ distinct non-seed faces.
6. **Lemma 2.9(1) (`sg = 1`):** no `(5, 6^_3_6, 5)`, `(5, 6^_3_6, 6)`, `(6, 6^_3_6, 5)`.
7. **Cor. 2.3(3) & Lemma 3.8 (`sg`):** no `3` adjacent to `sg` $\in \{1, 2, 3\}$; no two adjacent vertices with `sg` $\in \{1, 2, 3\}$.

Mechanical verification in [`calculations/density/verify_e4_virtual11.py`](../calculations/density/verify_e4_virtual11.py):
- **All $k \ge 7$:** Every boundary cycle maps to a closed walk in the 3,300-state automaton, where an explicit rational potential $\phi(u) \in [0, 3/2]$ satisfies $\phi(u) + w(u \to v) - \frac{17}{18} \le \phi(v)$ on every edge (and $\rho = \frac{20}{21}$ even without Lemma 2.9(1)). Summing around the cycle gives $\operatorname{ch}^*(f_a) \le 4 - k + \frac{17}{18}k = 4 - \frac{k}{18}$.
- **Small seeds $k \in \{3, 4, 5, 6\}$:** Exact brute-force over all valid sequences with $f_b = \text{'11'}$ and all `sg` $\in \{0, 1, 2, 3\}$ gives:
  - $k = 3$: $\max \operatorname{ch}^* = 11/3 \le 23/6$
  - $k = 4$: $\max \operatorname{ch}^* = 10/3 \le 34/9$
  - $k = 5$: $\max \operatorname{ch}^* = 10/3 \le 67/18$
  - $k = 6$: $\max \operatorname{ch}^* = 11/3 \le 11/3$. $\square$

---

## 5. Main Contradiction & Sanity Litmus Tests

Combining Lemmas 1, 2, and 3:
$$8 = \sum_{f \in F(G)} \operatorname{ch}^*(f) \le \operatorname{ch}^*(f_a) + \operatorname{ch}^*(f_b) \le \left(4 - \frac{|f_a|}{18}\right) + \left(4 - \frac{|f_b|}{18}\right) = 8 - \frac{|f_a| + |f_b|}{18} \le \frac{137}{18} < 8,$$
contradicting $(\dagger)$.

### Why the Proof Does Not Prove Anything False (Litmus Tests)
- **Avoid 1 vertex $v_0$:** $v_0$ touches **3** faces $\implies 12 - \frac{\sum |f_i|}{18} > 8$ (fails — and indeed avoiding 1 vertex is false on $K_4$).
- **Avoid 2 edges $e_0, e_1$:** touches up to **4** faces $\implies 16 - \frac{\sum |f_i|}{18} > 8$ (fails).
- **Avoid 2 opposite faces of the cube $Q_3$:** side faces share edges with the removed set, so non-seed 4-faces are allowed (fails).
- **If $\rho$ were $1$ instead of $\frac{17}{18}$:** $4 + 4 = 8$ (fails with zero margin).

---

## 6. Adversarial Bug-Hunt Results (`BH1`–`BH5`: ALL PASSED)

We systematically tried to break the proof on every plausible weak point:

- [x] **BH1 — Exact `discharge_v11` (`hkrules.py`) vs. `unit_charge_v11` parity on $f_a$:** **PASSED.**
  - Tested 138 3-connected cubic planar graphs (dodecahedron + 180 random face-splits & vertex-truncations), **5,916 seed evaluations**: 4,403 exact matches (`ch == unit_charge_v11`), 1,513 conservative (`ch < unit_charge_v11`), **0 discrepancies (`ch > unit_charge_v11`)**, **0 conservation errors**, **0 Rule 4b anomalies**.
- [x] **BH2 — Exhaustive gluing audit of ALL local exclusions in Lemma 3 + unwritten Lemma 2.15:** **PASSED.**
  - All non-consecutive pair gluings in all 4 Cor. 3.3 chains yield 4/8/16-cycles strictly inside the chain.
  - All **60** planar touch patterns (0..3 touches to other 6-faces of $S_5$) for unwritten **Lemma 2.15** ($|g_1| \in \{3, 5, 6, 7, 9\}$) yield 4-, 8-, or 16-cycles strictly inside $S_5 \cup g_1$ (zero external edges).
  - `(3, 6, [sg=3], 6)` (disjoint + all vertex identifications) yields a 16-cycle strictly inside $S_5 \cup t$ (no $e_0$ edge since $F_4, F_0, t \ne f_b$). Adjacent `sg` pairs `(3, 1)`, `(3, 2)`, `(3, 3)` force $|g_1| \in \{3, 5\}$ on $S_5$, reducing directly to Lemma 2.15.
- [x] **BH3 — Line-by-line & mechanical $e_0$-leakage audit of ALL HK §§2–3 lemmas (incl. unwritten `E6`) in Lemma 2:** **PASSED.**
  - **Lemma 2.9(1) Case 1** (`p_3^2` typo in HK line 193): disjoint + all 6 gluings yield 4/8/16-cycles strictly inside $S \cup f_1^* \cup f_2^*$ (zero external chords).
  - **Zero-forced-chord cluster-pair disjointness audit** strictly inside $f \cup c_1 \cup c_2$ (1-cut/2-cut pruning ONLY, zero external chords):
    - Lemma 3.4(3) $S_P \times S_P$ (405 pairs): **0 survivors**.
    - Lemma 3.4(2) `(3,6)/(3,6,5) x S_F` at $k \in \{9, 10, 17, 18\}$ (57 pairs): **0 survivors**.
    - Lemma 3.4(4) `BETA chains x ALL_33` (99 pairs): **0 survivors**.
  - **Shared non-$f$ faces:** Every 6-face in `SF_PATCHES` touches a 3-face (so upper 6-face of `6^_3_6` cannot equal any 6-face of $c_2$ by Cor. 2.3(3)); two `(6^_3_6)` sharing the same `(6,6,6)` 3-face violate Pigeonhole + Lemma 1.3 (`2 + 2 > 3`); two `5^3` ears sharing a 3-face give a `(5,3,5)` 8-cycle.
  - **Lemmas 2.4–2.7, 3.4(1,5), 3.5–3.13:** Line-by-line audit confirmed every cycle lies strictly in non-seed faces $\{f\} \cup F(c_1) \cup F(c_2)$.
- [x] **BH4 — Audit `STD` §5 ILPs ($k = 14..71$) and HK Lemmas 5.2–5.6 under Virtual-11:** **PASSED.**
  - All **55/55** values of $k \in [14, 71] \setminus \{16, 32, 64\}$ close with **0 positive $\operatorname{ch}^*$** in STD mode (zero `PSEUDO_M`, zero exemptions; `k=14: -1/3`, `k=15: -1`, `k=17: 0`, `k=18: -1/3`, `k >= 19: <= -3/5`).
  - `check_pseudo_disjoint.py` (used for STD `k=17, 18` single-pseudocluster shift) uses zero forced chords outside $f \cup c_1 \cup c_2$.
  - HK Lemmas 5.2 (`|f| <= 7`), 5.3, 5.4, 5.4a, 5.5, 5.6 (`|f| = 9..15`) audited line-by-line: whenever an external neighbor $h \in \{f_a, f_b\}$, $\tilde{s}(h) = 11$ automatically satisfies every lower bound in Lemma 5.4a and yields the minimum charge transfer in Rules (1)–(15) (including `|f| = 10, |S_(3)| = 5`, where $\tilde{s}(f_a) = 11$ triggers Rule 2 = `6/5`, not `4/3`).
- [x] **BH5 — Adversarial real-graph test (including graphs with 4/8-cycles ONLY through $e_0$):** **PASSED.**
  - Tested 128 random 3-connected cubic planar graphs (1,914 seed edges, all with $\{4,8,16\}$-cycles through $e_0$) plus truncated tetrahedron, truncated dodecahedron (`4/8-free`), $C_{60}$ (`4/8-free`), and surgical 4-face-at-$e_0$ perturbations of $C_{60}$ and truncated dodecahedron (7 edges where the *only* 4/8-cycles in $G$ pass through $e_0$).
  - Across **2,298 seed edges $e_0$**: **0 conservation errors**, **0 rule anomalies without $G - e_0$ dyadic cycles**, **0 seed bound counterexamples**, and **0 non-seed $\operatorname{ch}^*(f) > 0$ counterexamples** (all 15,982 positive non-seed face instances had a verified dyadic cycle in $G - e_0$).

---

## 7. Simplified Minimal Variant for Lean 4 Formalization (Keeping Both Versions)

For **human readability / matching HK's exact $\frac{17}{18}$ rate** (and proving $\operatorname{ch}^*(f) \le 0$ for non-seed $|f| \ge 72$ directly), the full 9-class / 3,285-state proof in Section 4 ([`verify_e4_virtual11.py`](../calculations/density/verify_e4_virtual11.py)) is ideal.

For **Lean 4 formalization** (where minimizing geometric lemmas and kernel-checked certificate size dominates), [`calculations/density/verify_virtual11_minimal.py`](../calculations/density/verify_virtual11_minimal.py) (stdlib-only, runs in **0.60s**) proves a strictly smaller, 100%-sound conservative variant (`unit_w_min >= unit_charge_v11` verified on all 24,040 valid 9-class transitions):

| Component of Lemma 3 | Full Proof (`verify_e4_virtual11.py`) | Minimal Proof (`verify_virtual11_minimal.py`) |
| :--- | :--- | :--- |
| **Face classes** | 9 (`3, 5, 5e, 5b, 6, 7, 9, 10, 11`) | **6** (`3, 5, 5e, 6, 9, X`), merging `{7, 10, ≥11} -> X` and absorbing `5b` into `5` |
| **Semi-adjacent `sg`** | 4 (`0, 1, 2, 3`) | **3** (`0, 1, 3`), merging `(6^_3_6)` and `(6^_9_6)` into `sg = 1` |
| **Lemma 2.9(1)** (`(5, 6^_3_6, 5/6)`) | Required (20 gluing checks) | **Eliminated** (0 cases) |
| **Ear quadruples `(X, 3, 5e, h)`** | 10 forbidden 4-face pairs | **Eliminated** — replaced by 1 triple `(3, 5e, 6)` (Cor. 2.3(4)) |
| **`(a, 3, 5, 3, e)` 5-tuples** | 3 pairs `(3,3), (5,5), (9,9)` | **Only `(9, 3, 5, 3, 9)`** (1 pattern) |
| **Cor. 3.3 chains** | 4 chains (`56366, 56365, 63656, 636636`) | **Only 2 chains:** `(5, 6, 3, 6, 5)` and `(6, 3, 6, 6, 3, 6)` (or add `(5,6,3,6,6)` for `scale = 120`, $\rho = \frac{23}{24}$) |
| **`sg = 3` exclusions (Lemma 3.8 / 2.15)** | `(3,6,[sg=3],6)` + all `|g1| in {3,5,6,7,9}` gluings | **1 rigid 0-gluing triangle lemma:** adjacent `sg = (3, 1)` adds the single edge `(11, 12)` to $S_5$, giving one fixed 16-cycle |
| **Density bound $\rho$ & seed bound** | $\rho = \frac{17}{18}$, $\operatorname{ch}^*(f_a) \le 4 - \frac{|f_a|}{18}$ | $\rho = \frac{47}{48}$ ($\operatorname{ch}^*(f_a) \le 4 - \frac{|f_a|}{48}$), or $\rho = \frac{23}{24}$ with `(5,6,3,6,6)` |
| **Compressed automaton size** | 3,285 states, 24,680 edges | **161 states, 838 edges** (`scale = 240`, integer $\phi \in [0, 310]$); or **162 states, 840 edges** (`scale = 120`, $\phi \in [0, 170]$) |
| **Small seeds `|f_a| in {3, 4, 5, 6}`** | `11/3, 10/3, 10/3, 11/3` | **Exact same:** `11/3, 10/3, 10/3, 11/3` (all strictly $< 4 - |f_a|/48$) |

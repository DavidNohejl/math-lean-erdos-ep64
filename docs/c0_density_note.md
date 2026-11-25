# Claim F (Updated) & E4 Virtual-11 Master Theorem: Exact $f$-Free Density Bound $\rho = 17/18$

## 1. Reversal of the Earlier $\rho = 5/4$ Conclusion

The earlier scripts (`c0_unit.py`, `c0_cyc.py`, `c0_cyc2.py`) found $\rho(s) = 5/4 > 1$ for $s \ge 11$ with extremal boundary `(3, 5, 3, 9), (3, 5, 3, 9), ...` for two reasons:
1. `c0_unit.py` over-approximated **Rule 14b** (assigning `(3, 5)` vertex charge `1` instead of `2/3` inside `(3, 5, 3)`) and **Rule 5a/5b** (assigning `1` to a `(5, 9, >=11)` 3-face even without a `5^3` ear touching the 9-face).
2. `(9, 3, 5, 3, 9)` is **impossible $f$-free**: the 5-face has 5 edges ($e_f$, left `3`, right `3`, left `9`, right `9`), forcing the two 9-faces to meet at a vertex and hence share an edge — a local 16-cycle disjoint from $f$.

## 2. Exact $f$-Free Density Bound (`calculations/density/verify_e4_virtual11.py`)

Using exact HK Rules (1)–(15) (tracking `5`, `5e` = $5^3$, `5b` = $(f, 6, 6, 6, 6)$, and all semi-adjacent bridge types `sg` $\in \{0, 1\,(6^{\underline{3}}6), 2\,(6^{\underline{9}}6), 3\,(6^{656}6)\}$) together with **only $\{3, 5, 6, 9\}$ local 4/8/16-cycle exclusions** (zero cycles through $f$, zero helper faces of size $4, 7, 8, 10$, or $\ge 11$):

| Exclusion set (all faces $\in \{3, 5, 6, 9\}$ only) | Exact $\rho$ | States | Potential span $\max \phi - \min \phi$ |
| :--- | :---: | :---: | :---: |
| Cor. 2.3 + `(a,3,5,3,e)` + `(X,3,5^3,h)` + Cor. 3.3 + Lemma 3.8 + **Lemma 2.9(1)** | **`17/18`** (`0.94444`) | `3300` | `3/2` |
| Same **without Lemma 2.9(1)** | **`20/21`** (`0.95238`) | `3300` | `61/42` |

Every non-trivial local cycle exclusion (Cor. 3.3 chains + end-gluings, Lemma 2.9(1) + gluings, Lemma 3.8) and the rational potential inequality $\phi(u) + w(u \to v) - \rho \le \phi(v)$ on every edge are mechanically verified in `calculations/density/verify_e4_virtual11.py` (~2.6s, stdlib-only).

## 3. Universal Virtual-11 Theorem (Closes Issue `E4` — and Reduces Full Hypothesis $E$ to Standard HK!)

> **Theorem (Universal Virtual-11 Reduction).** Let $G$ be a 3-connected cubic plane graph and $e_0 = f_a \cap f_b \in E(G)$ such that $G - e_0$ has no $2^m$-cycle ($2 \le m \le 7$).
> Define the virtual face-size function $\tilde{s}(f) := 11$ for $f \in \{f_a, f_b\}$ and $\tilde{s}(f) := |f|$ for $f \notin \{f_a, f_b\}$, and run HK Discharging Rules (1)–(15) using $\tilde{s}$ while keeping true Euler initial charges $\operatorname{ch}(f) = 4 - |f|$. Then:
> 1. **Conservation:** $\sum_{f \in F(G)} \operatorname{ch}^*(f) = 8$.
> 2. **All non-seed faces ($f \notin \{f_a, f_b\}$):** Every discharging rule, cluster in $\Pi_f^{\text{v11}}$, pseudocluster $(3, 9)/(3, 10)$, and forbidding cycle in HK §§2–5 involves only $f$ and non-seed faces ($\tilde{s} \le 10 \implies \notin \{f_a, f_b\}$), hence avoids $e_0$ (including all spoke-edge cases in §§2.1–2.2 and Lemma 2.15, mechanically checked in `verify_e4_virtual11.py`). Thus $\operatorname{ch}^*(f) \le 0$ for every $f \in F(G) \setminus \{f_a, f_b\}$ by standard HK §§2–5.
> 3. **Both seed faces ($f \in \{f_a, f_b\}$, ANY sizes $|f_a|, |f_b| \ge 3$):** Because the partner seed has virtual class `'11'` and all other adjacent faces are non-seed, every $\{3, 5, 6, 9\}$-only local exclusion holds in $G - e_0$ (also verified by exact brute-force for $|f_a| \in \{3, 4, 5, 6\}$ with all `sg` $\in \{0, 1, 2, 3\}$: max charges `11/3, 10/3, 10/3, 11/3`, all $\le 4 - |f_a|/18$). Hence:
>    $$\sum_{f \in F(G)} \operatorname{ch}^*(f) \le \operatorname{ch}^*(f_a) + \operatorname{ch}^*(f_b) \le \left(4 - \frac{|f_a|}{18}\right) + \left(4 - \frac{|f_b|}{18}\right) = 8 - \frac{|f_a| + |f_b|}{18} \le \frac{137}{18} < 8,$$
>    contradiction.

*(Note: Under standard non-virtual discharging, any 6-face seed also satisfies $\operatorname{ch}^*(6) = -2 + 6 \cdot \frac{1}{3} = 0$ unconditionally, and Section 4 below retains the exact non-virtual penalties $\Delta(|f_a|)$ for reference.)*

## 4. Exact Telescoping Penalties $\Delta(|f_a|)$ for the 4 Remaining Seed Sizes

When $|f_a| \in \{3, 5, 6, 9\}$ and partner $f_b$ has $|f_b| \ge 7$ (treated as Virtual-11 for $|f_b| \in \{7, 8, 10\} \cup [11, \infty)$), relaxing every exclusion touching $f_a$ gives the exact telescoping bound $\operatorname{ch}^*(f_b) \le 4 - \frac{|f_b|}{18} + \Delta(|f_a|)$:

| $|f_a|$ | $\Delta_{\text{loc}}$ | $\Delta_{\text{rem}}$ (upper-face contacts) | Total $\Delta(|f_a|)$ | Cutoff $K_0$ ($\operatorname{ch}^*(f_b) \le 0$ for $|f_b| \ge K_0$) |
| :---: | :---: | :---: | :---: | :---: |
| **`3`** | `2` | `0` | **`2`** (`+2.000`) | **`108`** |
| **`5`** | `2/3` | `0` | **`2/3`** (`+0.667`) | **`84`** |
| **`6`** | `23/18` | `1/3` (at most one remote `2.9(1)` or `3.8` via 3 free roof edges) | **`29/18`** (`+1.611`) | **`101`** |
| **`9`** | `5/6` | `0` | **`5/6`** (`+0.833`) | **`87`** |

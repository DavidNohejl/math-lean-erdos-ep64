# Notation Dictionary & Master Cluster Taxonomy

A comprehensive reference for the Heckman–Krakovski (HK 2013) discharging framework and the edge-avoidance variant (Hypothesis $E$) for the Erdős–Gyárfás conjecture in cubic plane graphs.

---

## 1. Core Graph & Surface Notation

| Symbol / Term | Definition & Formal Specification | Context / Literature Source |
| :--- | :--- | :--- |
| $G$ | A finite, simple, 3-connected cubic plane graph representing a hypothetical minimal counterexample to the Erdős–Gyárfás conjecture. | HK §1–§2 |
| $V(G), E(G), F(G)$ | The sets of vertices, edges, and faces of $G$, respectively. | HK §1 |
| $G^*$ | The dual plane graph of $G$, where faces of $G$ correspond to vertices of $G^*$, and adjacencies correspond to shared boundary edges. | HK §2 |
| $k$-vertex / $k$-face | A vertex of degree $k$, or a face bounded by $k$ vertices/edges (perimeter $\|f\| = k$). | HK §1 |
| $(p, q, r)$-vertex | A degree-3 vertex whose three incident faces have sizes $p, q, r$ arranged in cyclic order. | HK §1 |
| $\Gamma_G(v), \Gamma_G(f)$ | The set of faces incident to vertex $v \in V(G)$, and adjacent to face $f \in F(G)$, respectively. | HK §1 |
| $\|P\|$ | The length of a path $P$, defined strictly as its **number of vertices** (i.e., a path with $k$ edges has $\|P\| = k + 1$). | HK §1 |
| $[x, y]$ | The integer interval $\{x, x+1, \dots, y\}$. | HK §4 |
| $\Delta_H$ | The cycle spectrum of a subgraph $H \subseteq G$: the set of all cycle lengths occurring in $H$. | HK §4 |
| $2^m$-cycle / Dyadic Cycle | A simple cycle whose length is a positive integer power of two ($4, 8, 16, 32, 64, 128, \dots$). Such cycles are forbidden in counterexamples. | HK §1, §4 |
| $\alpha(k)$ | The smallest power of two strictly greater than $k$: $\alpha(k) = 2^{\lfloor \log_2 k \rfloor + 1}$. | HK Eq. (2) |

---

## 2. Discharging & Curvature Notation

| Symbol / Term | Definition & Formal Specification | Context / Literature Source |
| :--- | :--- | :--- |
| $\operatorname{ch}(x)$ | **Initial combinatorial curvature (Euler charge)**:<br>• For vertices: $\operatorname{ch}(v) = 4 - \operatorname{deg}(v) = 4 - 3 = +1$<br>• For faces: $\operatorname{ch}(f) = 4 - \|f\| = 4 - k$ | HK Lemma 5.1 |
| $\sum \operatorname{ch} = +8$ | Global total curvature sum over the sphere $\mathbb{S}^2$ derived directly from Euler's formula: $\sum_{v} (4 - \operatorname{deg}(v)) + \sum_{f} (4 - \|f\|) = 8$. | HK Lemma 5.1 |
| $\operatorname{Rules\ 1–15}$ | Local charge redistribution rules shifting curvature from positive vertices and small faces to neutral or large faces:<br>• Dual distance 0: Incident vertex-to-face transfers (Rule 15)<br>• Dual distance 1: Direct adjacent face-to-face transfers<br>• Dual distance 2: Semi-adjacent face transfers across linking edges | HK §5 |
| $\operatorname{total}(f)$ | Net total charge absorbed by face $f$ from incident vertices, adjacent faces, and attached clusters: $\operatorname{total}(f) = \sum_{c \in \Pi_f} \operatorname{ch}_f(c) + \frac{1}{3} \|V_s\|$. | HK §5 |
| $\operatorname{ch}^*(f)$ | **Final net charge** of face $f$: $\operatorname{ch}^*(f) = (4 - \|f\|) + \operatorname{total}(f)$. Discharging succeeds when $\operatorname{ch}^*(x) \le 0$ for all elements. | HK §5 |
| $\operatorname{fr}_f(X)$ | **Fractional charge rate** per boundary contact vertex: $\operatorname{fr}_f(X) = \frac{\operatorname{ch}_f(X)}{\|P(X)\|}$. | HK Lemma 5.4 |
| $\mu$ | **Universal supremum of fractional charge rate**: $\mu = \max_{X \in \mathfrak{S}_{\text{all}}} \operatorname{fr}_f(X) = \frac{17}{18} \approx 0.9444$ (attained by $(5^3, 3, 9, 3, 5^3)$). | HK Lemma 5.5 |
| $V_s$ | Set of boundary vertices on $\partial f$ not covered by any cluster contact path. Each slack vertex contributes default rate $\frac{1}{3}$ via Rule 15. | HK Eq. (13) |

---

## 3. Cluster & Topological Configuration Notation

| Symbol / Term | Definition & Formal Specification | Context / Literature Source |
| :--- | :--- | :--- |
| Cluster $c$ / $H$ | A connected subgraph formed by small faces $F(c) \subset F(G) \setminus \{f\}$ attaching to base face $f$. | HK §3 |
| $\mathfrak{S}_{\text{all}}$ | The set of **34 master cluster types** defined in HK Section 3 and Appendix 7. | HK §3 |
| $\mathfrak{S}_P, \mathfrak{S}_F$ | Subsets of cluster types used in cycle extension inequalities: $\mathfrak{S}_P \subseteq \mathfrak{S}_F$, with $\mathfrak{S}_F \setminus \mathfrak{S}_P = \{(3, 6), (3, 6, 5)\}$. | HK §3, §4 |
| $P(c)$ | **Boundary contact path**: Contiguous path $c \cap \partial f$ along the perimeter of $f$. | HK Lemma 3.4(1) |
| $\|P(c)\|$ | Number of vertices in the contact path $P(c)$ (spans $\|P(c)\| - 1$ boundary edges). | HK §3 |
| $\Upsilon_f$ | The collection of all valid candidate clusters attaching to face $f$. | HK §3 |
| $\Pi_f$ | Canonical, non-redundant, maximal subset of $\Upsilon_f$ whose contact paths along $\partial f$ are mutually vertex-disjoint. | HK §3, Lemma 3.4 |
| $S_X$ | Non-negative integer count of clusters of type $X \in \mathfrak{S}_{\text{all}}$ present in $\Pi_f$. | HK Eq. (13) |
| $\Omega(c)$ / $\Omega_S$ | **Extension set**: Set of non-negative integers $\omega$ such that detouring through cluster $c$ rather than along $P(c)$ produces a cycle of length $\|f\| + \omega$. | HK Lemma 4.1 |
| $M_X$ | **Maximal extension value** of cluster type $X$: $M_X = \max \Omega_X$. | HK Eq. (1) |
| $\beta(k, \dots)$ | Nonlinear adjustment function accounting for semi-adjacent bridge clusters $(6^{\underline{3}}6, \dots)$ in dyadic cycle avoidance: $\beta = \min\left(a_1 + a_2 + a_3, \left\lfloor \frac{\alpha(k)-k}{6} \right\rfloor\right)$. | HK §4, Eqs. (17, 18) |
| Pseudocluster $\hat{c}$ | Composite pairing of an elementary cluster (e.g., $(3)$ or $(3,5)$) with an adjacent $9$- or $10$-face along $\partial f$. Carries upgraded extensions $M \in \{7, 8, 11\}$. | HK Lemmas 3.14, 5.8 |

---

## 4. Edge-Avoidance Variant (Hypothesis $E$) Notation

| Symbol / Term | Definition & Formal Specification | Context / Literature Source |
| :--- | :--- | :--- |
| Hypothesis $E$ | Premise for contradiction: there exists a designated edge $e_0 \in E(G)$ such that **every** dyadic cycle in $G$ traverses $e_0$. | Project Core |
| $e_0$ | The single designated exempt edge. Cycles containing $e_0$ may have dyadic length; cycles avoiding $e_0$ cannot have lengths in $\{4, 8, 16, 32, 64, 128\}$. | Project Core |
| $f_a, f_b$ | The two root faces sharing the exempt edge $e_0$ (at dual distance $R = 0$). | Project Core |
| $R$ | **Dual radius** distance in $G^*$ measured from $e_0$:<br>• $R_{\text{transfer}} \le 2$: Reach of HK charge operations<br>• $R \le 3$: Local combinatorial patch search boundary<br>• $R_{\text{witness}} \le 6$: Theoretical path reach of HK cycle witnesses (Corollary 1.2) | Project Core |
| $c_0$ | The unique cluster on $\partial f$ that contains $e_0$. Since clusters in $\Pi_f$ are disjoint, at most one cluster can satisfy $e_0 \in E(c)$, enforcing $\sum S_{X^*} \le 1$. | ILP Edge-Exempt |
| $\Omega'(c_0)$ / $M'_{c_0}$ | **Degraded extension set and maximum**: Detours through $c_0$ that avoid $e_0$, i.e., $\Omega(H(c_0) \setminus \{e_0\})$. | ILP Edge-Exempt |
| $\Delta M$ | Cluster extension perturbation parameter ($\Delta M = M_X - M'_X$) used in relaxed boundary integer linear programs. | ILP Edge-Exempt |
| $X^*v$ | Starred cluster variable notation representing cluster type $X$ containing $e_0$ at local edge index $v$. | `exempt_cluster.py` |
| `grow4` / `grow_root` | Combinatorial backtracking engine generating explicit planar patches up to $R \le 3$ with face size cap $\|f\| \le 13$. | Search Engine |
| `ilps.py` / `exempt_cluster.py` | Integer linear programming verification modules proving $\operatorname{ch}^*(f) \le 0$ for faces $\|f\| \ge 14$. | Discharging Solver |

---

## 5. Master Cluster Taxonomy: Heckman–Krakovski $\mathfrak{S}_{\text{all}}$

The following table details all 34 master cluster types from HK §3, Lemma 5.4, and Appendix 7, including boundary contact length $\|P(X)\|$, nominal extension set $\Omega_X$, maximum nominal extension $M_X$, charge delivered $\operatorname{ch}_f(X)$ into target face $f$ for $\|f\| \ge 10$, and fractional rate $\operatorname{fr}_f(X)$.

| Index | Cluster Name / Symbol | Contact Length $\|P(X)\|$ | Extension Set $\Omega_X$ | Max Extension $M_X$ | Charge $\operatorname{ch}_f(X)$ ($\|f\| \ge 10$) | Fractional Rate $\operatorname{fr}_f(X)$ |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| 1 | $(3)$ | $2$ | $\{0, 1\}$ | $1$ | Conditional (Lemma 5.4) | $\frac{2}{3} \dots \frac{3}{4}$ |
| 2 | $(5)$ | $2$ | $\{0, 3\}$ | $3$ | $1$ | $\frac{1}{2}$ |
| 3 | $(3, 5)$ | $3$ | $[0, 3]$ | $3$ | Conditional (Lemma 5.4) | $\frac{7}{9} \dots \frac{8}{9}$ |
| 4 | $(3, 5, 3)$ | $4$ | $[0, 3]$ | $3$ | $\frac{8}{3}$ | $\frac{2}{3}$ |
| 5 | $(6, 3, 6)$ | $4$ | $[0, 4] \setminus \{2\}$ | $4$ | $\frac{10}{3}$ | $\frac{5}{6}$ |
| 6 | $(6, 3, 6, 5)$ | $5$ | $[0, 6] \setminus \{2\}$ | $6$ | $4$ | $\frac{4}{5}$ |
| 7 | $(3, 6, 6, 3)$ | $5$ | $[0, 6]$ | $6$ | $\frac{11}{3}$ | $\frac{11}{15}$ |
| 8 | $(3, 5, 6, 3)$ | $5$ | $[0, 5] \setminus \{2\}$ | $5$ | $4$ | $\frac{4}{5}$ |
| 9 | $(6, 3, 6, 6, 3)$ | $6$ | $[0, 8] \setminus \{5\}$ | $8$ | $5$ | $\frac{5}{6}$ |
| 10 | $(6, 3, 6, 5, 3)$ | $6$ | $[0, 7] \setminus \{2, 5\}$ | $7$ | $\frac{16}{3}$ | $\frac{8}{9}$ |
| 11 | $(3, 6)$ | $3$ | $[0, 4] \setminus \{2\}$ | $4$ | $2$ | $\frac{2}{3}$ |
| 12 | $(3, 6, 5)$ | $4$ | $[0, 5] \setminus \{2\}$ | $5$ | $\frac{8}{3}$ | $\frac{2}{3}$ |
| 13 | $(9, 3, 5, 3)$ | $5$ | $[0, 8] \setminus \{5\}$ | $8$ | $\frac{11}{3}$ | $\frac{11}{15}$ |
| 14 | $(3, 9, 3, 5, 3)$ | $6$ | $[0, 8] \setminus \{5\}$ | $8$ | $\frac{29}{6}$ | $\frac{29}{36}$ |
| 15 | $(3, 9, 3, 5)$ | $5$ | $[0, 7] \setminus \{2, 5\}$ | $7$ | $\frac{25}{6}$ | $\frac{5}{6}$ |
| 16 | $(5, 3, 9, 3, 5)$ | $6$ | $[0, 7] \setminus \{2, 5\}$ | $7$ | $\frac{16}{3}$ | $\frac{8}{9}$ |
| 17 | $(3, 6, 6, 3, 6, 6, 3)$ | $8$ | $[0, 10]$ | $10$ | $\frac{20}{3}$ | $\frac{5}{6}$ |
| 18 | $(3, 6, 5, 6, 3)$ | $6$ | $[0, 8] \setminus \{5\}$ | $8$ | $\frac{13}{3}$ | $\frac{13}{18}$ |
| 19 | $(9, 3, 6)$ | $4$ | $[0, 7] \setminus \{2, 5\}$ | $7$ | $\frac{8}{3}$ | $\frac{2}{3}$ |
| 20 | $(3, 9, 3, 6)$ | $5$ | $[0, 7] \setminus \{2, 5\}$ | $7$ | $\frac{23}{6}$ | $\frac{23}{30}$ |
| 21 | $(3, 5^3)$ | $3$ | $[0, 4]$ | $4$ | $\frac{8}{3}$ | $\frac{8}{9}$ |
| 22 | $(6^{656}6)$ | $3$ | $\{0\}$ | $0$ | $\frac{7}{6}$ | $\frac{7}{18}$ |
| 23 | $(6^6 5^6 6)$ | $4$ | $\{0\}$ | $0$ | $2$ | $\frac{1}{2}$ |
| 24 | $(6^{\underline{3}}6)$ | $3$ | $\{0, 6\}$ | $6$ | $2$ | $\frac{2}{3}$ |
| 25 | $(6^{\underline{3}}6, 5)$ | $4$ | $\{0, 6\}$ | $6$ | $\frac{8}{3}$ | $\frac{2}{3}$ |
| 26 | $(6^{\underline{3}}6, 5, 3)$ | $5$ | $[0, 8] \setminus \{5\}$ | $8$ | $4$ | $\frac{4}{5}$ |
| 27 | $(6^{\underline{3}}6, 6, 3)$ | $5$ | $[0, 9] \setminus \{2\}$ | $9$ | $\frac{11}{3}$ | $\frac{11}{15}$ |
| 28 | $(6^{\underline{9}}6)$ | $3$ | $\{0, 6\}$ | $6$ | $\frac{5}{3}$ | $\frac{5}{9}$ |
| 29 | $(9, 3, 5^3)$ | $4$ | $[0, 8] \setminus \{5\}$ | $8$ | $\frac{19}{6}$ | $\frac{19}{24}$ |
| 30 | $(3, 9, 3, 5^3)$ | $5$ | $[0, 8] \setminus \{5\}$ | $8$ | $\frac{13}{3}$ | $\frac{13}{15}$ |
| 31 | $(5, 9, 3, 5^3)$ | $5$ | $[0, 7] \setminus \{2, 5\}$ | $7$ | $\frac{23}{6}$ | $\frac{23}{30}$ |
| 32 | $(5, 3, 9, 3, 5^3)$ | $6$ | $[0, 8] \setminus \{5\}$ | $8$ | $\frac{11}{2}$ | $\frac{11}{12}$ |
| 33 | $(5^3, 3, 9, 3, 5^3)$ | $6$ | $[0, 9] \setminus \{2\}$ | $9$ | $\frac{17}{3}$ | $\mathbf{\frac{17}{18}}$ (Max $\mu$) |
| 34 | $(5^3, 3, 9, 5, 9, 3, 5^3)$ | $8$ | $[0, 14]$ | $14$ | $\frac{20}{3}$ | $\frac{5}{6}$ |

---

## 6. Variable Sub-Types & Pseudocluster Extensions

When elementary clusters $(3)$ and $(3,5)$ send high charge into $f$, HK Lemma 5.4 and Lemma 5.8 require that they sit adjacent to $9$- or $10$-faces along $\partial f$. In mathematical programming, they are tracked as sub-types coupled with their corresponding pseudoclusters, raising their maximum detour extensions:

| Sub-Variable | Base Cluster $X$ | Condition (Adjacency along $\partial f$) | Inflow Charge $\operatorname{ch}_f(X)$ | Nominal $M_X$ | Coupled Pseudocluster | Upgraded Extension $M_{\text{pseudo}}$ |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: |
| $(3)^{3/2}$ | $(3)$ | Adjacent to a 9-face along $f$ | $\frac{3}{2}$ | $1$ | $(3, 9)$ | **$7$** |
| $(3)^{7/5}$ | $(3)$ | Adjacent to exactly one 10-face along $f$ | $\frac{7}{5}$ | $1$ | $(3, 10)$ | **$8$** |
| $(3)^{4/3}$ | $(3)$ | Adjacent to two 10-faces along $f$ | $\frac{4}{3}$ | $1$ | $(10, 3, 10)$ | **$11$** |
| $(3, 5)^{8/3}$ | $(3, 5)$ | Triangle end adjacent to a 9-face along $f$ | $\frac{8}{3}$ | $3$ | $(9, 3, 5)$ | **$7$** |
| $(3, 5)^{7/3}$ | $(3, 5)$ | Triangle end adjacent to a 10-face along $f$ | $\frac{7}{3}$ | $3$ | $(10, 3, 5)$ | **$8$** |
# Erdős-Gyárfás Conjecture for Cubic Planar Graphs
 
**Christopher Carl Heckman**  
School of Mathematical and Statistical Sciences  
Arizona State University  
Tempe, AZ 85287 - 1804  
checkman@math.asu.edu  
 
**Roi Krakovski**  
Department of Computer Science  
Ben-Gurion University  
Beer-Sheva, 84105, Israel  
roikr@math.bgu.ac.il  
 
Submitted: May 23, 2011; Accepted: Mar 30, 2013; Published: Apr 9, 2013  
 
---
 
## Abstract
 
In 1995, Paul Erdős and András Gyárfás conjectured that for every graph of minimum degree at least 3, there exists a non-negative integer $m$ such that $G$ contains a simple cycle of length $2^m$. In this paper, we prove that the conjecture holds for 3-connected cubic planar graphs. The proof is long, computer-based in parts, and employs the Discharging Method in a novel way.
 
**Keywords:** Erdős-Gyárfás Conjecture, Cycles of prescribed lengths, Cubic graphs.
 
---
 
## 1. Introduction
 
In this paper all graphs are finite and simple. Paths and cycles are simple, that is, have no "repeated" vertices. A $k$-cycle is a cycle of length $k$. The well-known Erdős-Gyárfás conjecture [1] states that every graph of minimum degree at least 3 contains a $2^m$-cycle, for some $m \ge 2$.
 
A graph is planar if it can be embedded in the plane without crossing edges. A plane graph is an embedded planar graph. A graph $G$ is 3-connected if $|V(G)| \ge 4$ and there is no $S \subseteq V(G)$ such that $|S| < 3$ and $G \setminus S$ is disconnected ($\setminus$ denotes deletion). A graph $G$ is cubic if every vertex of $G$ is of degree three.
 
By computer searches, Markström [2] verified the conjecture for cubic graphs of order at most 29, and found that the smallest cubic planar graph with no 4- or 8-cycles has 24 vertices (see Figure 1). Note that this graph contains a 16-cycle. Shauger [3] proved the conjecture for $K_{1,m}$-free graphs of minimum degree at least $m + 1$ or maximum degree at least $2m - 1$. Daniel and Shauger [4] proved the conjecture for planar claw-free graphs.
 
The following is the main result of this paper.
 
**Theorem 1.1.** Every 3-connected cubic planar graph contains a $2^m$-cycle, for some $2 \le m \le 7$.
 
It is not clear whether 1.1 is tight. It is possible that $2 \le m \le 7$ in 1.1 can be replaced with $2 \le m \le 4$. The proof of 1.1 implies the following corollary (which implies a linear time algorithm for detecting a $2^m$-cycle):
 
**Corollary 1.2.** There exists an absolute constant, $c$, such that every 3-connected cubic plane graph $G$ has a face $f \in F(G)$ with $|f| \le 71$ and a subgraph $H \subseteq G$ with $|V(H)| \le c$ such that the following holds:
1. $f \subseteq H$ and for every $v \in V(H)$ there exists $u \in V(f)$ and a path of length at most six between $v$ and $u$ in $H$.
2. $H$ contains a $2^m$-cycle, for some $2 \le m \le 7$.
We say that two cycles in a graph intersect if they have at least one vertex in common. Thus, if two cycles in a cubic graph intersect, then they have at least one edge in common.
 
It is well-known that two distinct faces in a 3-connected plane graph have at most one edge in common (or equivalently, the dual graph of a 3-connected plane graph is simple). As this fact is used frequently, it is stated in the following lemma.
 
**Lemma 1.3.** Let $G$ be a 3-connected cubic plane graph, and let $f_1, f_2 \in F(G)$ be distinct. Then either $f_1$ and $f_2$ are disjoint, or $V(f_1) \cap V(f_2) = \{u, v\}$ and $uv \in E(G)$.
 
For a graph $G$, we denote by $G \setminus X$ the graph obtained by deleting $X$, where $X$ can be a vertex or an edge, or a set of vertices or edges. For a set $X \subseteq V(G)$ we denote by $G[X]$ the subgraph of $G$ induced by the vertices of $X$. Similarly, for a set $X \subseteq E(G)$, $G[X]$ is the subgraph of $G$ induced by the edges of $X$.
 
For subgraphs $A_1, A_2 \subseteq G$, disjoint means vertex-disjoint. By $A_1 \cup A_2$ we mean the subgraph of $G$ with vertex-set $V(A_1) \cup V(A_2)$ and edge-set $E(A_1) \cup E(A_2)$.
 
Let $P$ be a path (we consider paths as subgraphs). It is said to be an $(s, t)$-path if its ends are $s$ and $t$. The length of $P$, denoted $|P|$, is its number of vertices (note the unusual notation). If $P = \emptyset$, then $|P| = 0$; otherwise $s \ne t$ or $|P| = 1$. Let $S \subseteq G$. We say that $P$ is internally-disjoint from $S$, if $P$ and $S$ are disjoint except possibly for the endpoints of $P$.
 
Let $H$ be a 2-connected plane graph. The set of vertices, edges and faces of $H$ are denoted by $V(H)$, $E(H)$ and $F(H)$, respectively. A vertex $v \in V(H)$ is a $k$-vertex if its degree is $k$. Similarly, a face $f \in F(H)$ is a $k$-face if $|V(f)| = k$ and the cardinality $k$ is denoted as $|f|$. We write $\le k$ ($\ge k$) for integers smaller or equal (greater or equal) to $k$.
 
For a $k$-vertex $v \in V(H)$ we denote by $\Gamma_H(v)$ the set of faces incident with $v$. A vertex $v$ is a $(a_1, \dots, a_k)$-vertex, if it is a $k$-vertex and the faces incident with $v$ have size (in either a clockwise or an anti-clockwise order around $v$) $a_1, \dots, a_k$.
 
For a face $f \in F(H)$, we denote by $\Gamma_H(f)$ the set of faces adjacent to $f$. A face $f$ is a $(a_1, \dots, a_k)$-face, if it is a $k$-face and the faces adjacent to $f$ have size (in either a clockwise or an anti-clockwise order around $f$) $a_1, \dots, a_k$.
 
If $C$ is a cycle in a plane graph then $\operatorname{int}(C)$ ($\operatorname{ext}(C)$) is the set of vertices and edges inside (outside) $C$ but not on $C$.
 
### Sketch of Proof
 
We prove 1.1 by a way of contradiction. Suppose that the theorem is false and let $G$ be a counterexample. We start by defining a set $\mathfrak{S}_{\text{all}}$ of graphs having some special properties. Then for every $f \in F(G)$ we define a set of subgraphs of $G$, $\Pi_f$, as follows:
1. Every member of $\Pi_f$ is isomorphic to some member of $\mathfrak{S}_{\text{all}}$.
2. The members of $\Pi_f$ are "almost" pairwise disjoint.
3. Every member of $\Pi_f$ has at least one edge in common with $f$.
4. Subject to (1), (2) and (3), $|\Pi_f|$ is maximal.
For each $X \in \mathfrak{S}_{\text{all}}$, let $S_X$ be the number of graphs in $\Pi_f$ isomorphic to $X$. Then, by the assumption that $G$ contains no $2^m$-cycles ($m = 2, \dots, 7$), we show that for every $X \in \mathfrak{S}_{\text{all}}$ there is a constant $c_X$ such that $\sum_{X \in \mathfrak{S}_{\text{all}}} S_X \cdot c_X \le \varphi(|f|)$. (Where $\varphi: \mathbb{N} \to \mathbb{N}$ is a predefined function and $\mathbb{N}$ is the set of positive integers.) Then, using the Discharging Method, we show that there is a face $f \in F(G)$ for which $\sum_{X \in \mathfrak{S}_{\text{all}}} S_X \cdot c_X > \varphi(|f|)$; thus obtaining a contradiction to the existence of $G$.
 
### Organization
 
In Section 2 we study the intersection between sets of faces of relatively small lengths in a counterexample, $G$. In Section 3 the set $\mathfrak{S}_{\text{all}}$ is defined, and for every $f \in F(G)$, the set $\Pi_f$ is constructed. In Section 4, we show how the members of $\Pi_f$ are used to construct cycles of prescribed lengths. Finally, in Section 5, the main theorem is proved using the discharging method. This is done by formulating and solving a set of integer linear programs.
 
---
 
## 2. Basic Properties of a Counterexample
 
Throughout $G$ denotes a counterexample to 1.1, that is,
$$(\ast) \quad G \text{ is a 3-connected plane graph with no } 2^m\text{-cycles } (m = 2, \dots, 7).$$
 
The following topological lemma will be useful.
 
**Lemma 2.1.** Let $C$ be a cycle of $G$ and let $v_1, u_1, v_2$ and $u_2$ be four vertices of $C$ appearing in order in a clockwise (or anti-clockwise) traversal of $C$ starting from $v_1$. Then there do not exist two disjoint paths $P$ and $Q$, internally disjoint from $C$, such that $P$ is a $(v_1, v_2)$-path, $Q$ is a $(u_1, u_2)$-path, and $V(P), V(Q) \subseteq V(f)$ for some $f \in F(G)$.
 
 *Proof.* Assume for a contradiction that such $P, Q$, and $f \in F(G)$ exist.

1. Because $v_1, u_1, v_2, u_2$ appear in cyclic order on $C$, they are distinct and $v_1 v_2, u_1 u_2 \notin E(C)$. Since $P$ and $Q$ are internally disjoint from $C$, their open interiors $P^\circ := P \setminus \{v_1, v_2\}$ and $Q^\circ := Q \setminus \{u_1, u_2\}$ are non-empty, connected, and disjoint from $C$. Let $C_1, C_2$ be the two internally disjoint $(v_1, v_2)$-arcs of $C$, with $u_1 \in C_1 \setminus \{v_1, v_2\}$ and $u_2 \in C_2 \setminus \{v_1, v_2\}$.
2. By the Jordan Curve Theorem, $S^2 \setminus C$ has two open components, $D_{\text{in}}$ and $D_{\text{out}}$. Since $f$ is a connected open component of $S^2 \setminus G$ and $C \subseteq G$, it lies in one of them; without loss of generality, $f \subseteq D_{\text{in}}$.
3. Since $P^\circ$ is connected and disjoint from $C$, either $P^\circ \subseteq D_{\text{in}}$ or $P^\circ \subseteq D_{\text{out}}$. If $P^\circ \subseteq D_{\text{in}}$, then $P^\circ$ partitions $D_{\text{in}} \setminus P^\circ$ into two disjoint open regions $R_1, R_2$ with $\partial R_i = P \cup C_i$. Because $f \subseteq D_{\text{in}}$ is connected and disjoint from $P \subseteq G$, it lies in one of them, say $f \subseteq R_1$. Then $u_2 \notin R_1 \cup P \cup C_1 = \overline{R_1} \supseteq \overline{f} \supseteq V(f)$, contradicting $u_2 \in V(Q) \subseteq V(f)$. Hence $P^\circ \subseteq D_{\text{out}}$, and by symmetry $Q^\circ \subseteq D_{\text{out}}$.
4. Now $P^\circ$ partitions $D_{\text{out}} \setminus P^\circ$ into two disjoint open regions $E_1, E_2$ with $\partial E_i = P \cup C_i$. Since $Q^\circ \subseteq D_{\text{out}}$ is connected and disjoint from $P^\circ$, it lies in one of them, say $Q^\circ \subseteq E_1$. Then $u_2 \in \overline{Q^\circ} \subseteq \overline{E_1} = E_1 \cup P \cup C_1$, contradicting $u_2 \in C_2 \setminus \{v_1, v_2\}$. $\square$

The following lemma is straightforward.
 
**Lemma 2.2.** For $m = 2, \dots, 7$, the following holds in $G$:
1. Let $f_1, \dots, f_k \in F(G)$ be distinct such that the subgraph of the dual graph of $G$, induced by the vertices corresponding to $f_1, \dots, f_k$ is a tree (i.e., a connected acyclic graph). Then $\sum_{i=1}^k |f_i| \ne 2(k - 1) + 2^m$.
2. If $v \in V(G)$ is a $(p, q, r)$-vertex ($p, q, r \in \mathbb{N}$), then $p + q + r \ne 6 + 2^m$.
3. Let $f_1, f_2 \in F(G)$ be adjacent. Let $g_1, g_2, g_3 \in F(G) \setminus \{f_1, f_2\}$ be distinct 3-faces, and suppose that for $i = 1, 2$, $g_i$ is adjacent to $f_1$ and $f_2$. Then $g_3$ is disjoint from at least one of $f_1$ and $f_2$.

*Proof.* Since $G$ is a 3-connected cubic plane graph, every face boundary $\partial f$ is a simple cycle, any two distinct faces share at most one edge (Lemma 1.3), and two distinct faces sharing a vertex must share an edge (since $\deg_G(x) = 3$ for all $x \in V(G)$).

1. Let $T = G^*[\{f_1, \dots, f_k\}]$. We show by induction on $k \ge 1$ that the symmetric difference $C := \partial f_1 \triangle \dots \triangle \partial f_k$ is a simple cycle of length $\sum_{i=1}^k |f_i| - 2(k - 1)$. For $k = 1$, $C = \partial f_1$ has length $|f_1|$. For $k \ge 2$, let $f_k$ be a leaf of $T$ adjacent to a unique $f_j$ ($j < k$). By Lemma 1.3, $E(f_k) \cap E(f_j) = \{e\}$ for a single edge $e = xy$, and $f_k$ shares no edge (hence no vertex) with any $f_i$ for $i \in \{1, \dots, k-1\} \setminus \{j\}$. By induction, $C' := \partial f_1 \triangle \dots \triangle \partial f_{k-1}$ is a simple cycle of length $\sum_{i=1}^{k-1} |f_i| - 2(k - 2)$ containing $e$. Since $V(C') \cap V(\partial f_k) = \{x, y\}$ and $E(C') \cap E(\partial f_k) = \{e\}$, $C = (C' \setminus \{e\}) \cup (\partial f_k \setminus \{e\})$ is a simple cycle of length $|C'| + |f_k| - 2 = \sum_{i=1}^k |f_i| - 2(k - 1)$. As $G$ has no $2^m$-cycles ($m = 2, \dots, 7$), $\sum_{i=1}^k |f_i| \ne 2(k - 1) + 2^m$.

2. Let $e_1 = v u_1$, $e_2 = v u_2$, $e_3 = v u_3$ be the edges incident to $v$, and let $f_1, f_2, f_3$ be the incident faces of sizes $p, q, r$ such that $f_1$ is incident to $e_2, e_3$, $f_2$ to $e_3, e_1$, and $f_3$ to $e_1, e_2$. By 3-connectivity, $f_1, f_2, f_3$ are distinct, and by Lemma 1.3 their pairwise intersections are $V(f_1) \cap V(f_2) = \{v, u_3\}$, $V(f_2) \cap V(f_3) = \{v, u_1\}$, and $V(f_3) \cap V(f_1) = \{v, u_2\}$. Thus the paths $P_1 := \partial f_1 - v$, $P_2 := \partial f_2 - v$, and $P_3 := \partial f_3 - v$ (of lengths $p - 2$, $q - 2$, and $r - 2$) are pairwise internally disjoint and meet only at $u_1, u_2, u_3$. Their union $P_1 \cup P_2 \cup P_3$ is a simple cycle of length $p + q + r - 6$. Since $G$ has no $2^m$-cycles ($m = 2, \dots, 7$), $p + q + r \ne 6 + 2^m$.

3. By Lemma 1.3, $E(f_1) \cap E(f_2) = \{uv\}$ for a unique edge $uv$. Suppose a 3-face $g \in F(G) \setminus \{f_1, f_2\}$ intersects both $f_1$ and $f_2$. Since $G$ is cubic, $g$ shares an edge $e_1$ with $f_1$ and an edge $e_2$ with $f_2$; these edges are distinct because each edge lies on only two faces. As $|g| = 3$, $e_1$ and $e_2$ meet at a vertex $w \in V(g)$. The three faces incident to $w$ are $g, f_1, f_2$, so the third edge at $w$ belongs to $E(f_1) \cap E(f_2) = \{uv\}$, forcing $w \in \{u, v\}$. Since each of $u$ and $v$ is incident to only one face other than $f_1$ and $f_2$, at most two distinct 3-faces in $F(G) \setminus \{f_1, f_2\}$ can intersect both $f_1$ and $f_2$. As $g_1$ and $g_2$ already do, $g_3$ must be disjoint from at least one of $f_1$ and $f_2$. $\square$

The following corollary will be used frequently.
 
**Corollary 2.3.** The following holds for $G$:
- (0) there are no 4-, 8- or 16-cycles.
- (1) no two 3-faces are adjacent.
- (2) no two 5-faces are adjacent.
- (3) a 6-face is adjacent to at most one 3-face.
- (4) $G$ contains no (3, 5, 6)-vertex.
- (5) no two 9-faces are adjacent.
- (6) $G$ contains no (9, 3, 10)-vertex.
### 2.1 Properties of a 3-face not adjacent to 5-faces
 
Let $f \in F(G)$ be a 3-face in $G$. Let $x_1, x_2, x_3$ be the vertices of $f$ in a cyclic clockwise ordering. Let $y_i$ ($i = 1, 2, 3$) be the neighbor of $x_i$ other than $x_{i-1}$ and $x_{i+1}$. Set $x_4 := x_1$, $x_0 := x_3$, $y_4 := y_1$, and $y_0 := y_3$. As $G$ is simple, $y_i \notin V(f)$. By 2.3(0), for distinct $1 \le i, j \le 3$, $y_i \ne y_j$. Let $f_i \in F(G) \setminus \{f\}$ ($i = 1, 2, 3$) such that $f_i$ is incident to $x_i x_{i+1}$. Suppose $f_i = x_i y_i p_1^i p_2^i \dots p_{|f_i|-4}^i y_{i+1} x_{i+1}$ and let $P^i = p_1^i p_2^i \dots p_{|f_i|-4}^i$. By 1.3, $V(f_i) \cap V(f_{i+1}) = \{x_{i+1}, y_{i+1}\}$, and hence for distinct $1 \le i, j \le 3$, $P^i$ and $P^{i+1}$ are disjoint. Also by 2.3(0,1), $|P^i| \ge 1$ for $i = 1, 2, 3$. Let
$$S = f_1 \cup f_2 \cup f_3.$$
 
Two disjoint faces $f', f'' \in F(G)$ are called semi-adjacent if there exist $v \in V(f')$ and $u \in V(f'')$ such that $uv \in E(G)$. Note that cubicity of $G$ implies that a $k$-face has at most $k$ semi-adjacent faces. For $i = 1, 2, 3$ let $g_i$ be the face incident with $y_i$, other than $f_{i-1}$ and $f_i$. Then $g_1, g_2, g_3$ are the three semi-adjacent faces of $f$.
 
#### 2.1.1 Properties of a 3-face adjacent to three 6-faces
 
Assume that $|f_i| = 6$ for $i = 1, 2, 3$. The following claim follows merely from 2.3(0).
 
**Claim 2.4.** Let $1 \le i \le 3$, $1 \le j \le 2$ and let $Q$ be a $(p_j^i, p_j^{i+1})$-path internally disjoint from $S$ (where $p_j^4 := p_j^1$). Then $|Q| = 5$ or $|Q| \ge 13$.
 *Proof.* In §2.1.1, $S = f_1 \cup f_2 \cup f_3$ consists of three 6-faces $f_i = x_i y_i p_1^i p_2^i y_{i+1} x_{i+1}$ around the 3-face $f = x_1 x_2 x_3$, and by Lemma 1.3 and Corollary 2.3(0) all 12 vertices of $S$ are distinct. By rotational symmetry of $S$ and reflection across $x_2 y_2$ (which swaps $f_1 \leftrightarrow f_2$ and $(p_1^1, p_1^2) \leftrightarrow (p_2^2, p_2^1)$), we may assume $i = 1$ and $j = 1$, so $Q$ is a $(p_1^1, p_1^2)$-path with $\vert{}Q\vert{} \ge 2$ vertices ($\vert{}Q\vert{} - 1$ edges).

Because $Q$ is internally disjoint from $S$ and $p_1^1 p_1^2 \notin E(S)$, combining $Q$ with any $(p_1^1, p_1^2)$-path $R_k \subseteq S$ of $k$ edges yields a simple cycle of length $k + \vert{}Q\vert{} - 1$. The following paths in $S$ rule out every value $\vert{}Q\vert{} \in [2, 12] \setminus \{5\}$ via Corollary 2.3(0) (no 4-, 8-, or 16-cycles):

| Edges $k$ | Path $R_k \subseteq S$ | Cycle length $k + \vert{}Q\vert{} - 1$ | Excluded $\Vert{}Q\Vert{}$ |
| --- | --- | --- | --- |
| $3$ | $p_1^1 p_2^1 y_2 p_1^2$ | $\Vert{}Q\Vert{} + 2$ | $2, 6$ |
| $5$ | $p_1^1 y_1 x_1 x_2 y_2 p_1^2$ | $\Vert{}Q\Vert{} + 4$ | $4, 12$ |
| $6$ | $p_1^1 y_1 x_1 x_3 x_2 y_2 p_1^2$ | $\Vert{}Q\Vert{} + 5$ | $3, 11$ |
| $7$ | $p_1^1 y_1 x_1 x_2 x_3 y_3 p_2^2 p_1^2$ | $\Vert{}Q\Vert{} + 6$ | $10$ |
| $8$ | $p_1^1 y_1 p_2^3 p_1^3 y_3 x_3 x_2 y_2 p_1^2$ | $\Vert{}Q\Vert{} + 7$ | $9$ |
| $9$ | $p_1^1 y_1 p_2^3 p_1^3 y_3 x_3 x_1 x_2 y_2 p_1^2$ | $\Vert{}Q\Vert{} + 8$ | $8$ |
| $10$ | $p_1^1 p_2^1 y_2 x_2 x_1 y_1 p_2^3 p_1^3 y_3 p_2^2 p_1^2$ | $\Vert{}Q\Vert{} + 9$ | $7$ |

Hence $\vert{}Q\vert{} = 5$ or $\vert{}Q\vert{} \ge 13$. $\square$

**Lemma 2.5.** Let $f^\ast \in F(G) \setminus \{f, f_1, f_2, f_3\}$ and suppose $V(f^\ast) \cap V(S) \ne \emptyset$.
1. If $f^\ast = g_i$ (for some $1 \le i \le 3$) and $|f^\ast| \le 18$, then $|V(S) \cap V(g_i)| = 3$.
2. If $|f^\ast| \le 9$ and $f^\ast \ne g_i$ (for some $i = 1, 2, 3$) then $|V(S) \cap V(f^\ast)| = 2$.
*Proof.* (1) Without loss of generality assume that $f^\ast = g_1$. Let $k = |V(g_1)| - 3$. Put $q_0 := p_2^3$, $q_{k+1} := p_1^1$ and $q_{k+2} = y_1$. Let $Q := q_1 \dots q_k$ be a path on $g_1$ such that for $0 \le i \le k$, $q_i q_{i+1} \in E(g_1)$. As $q_0, q_{k+1}, q_{k+2} \in V(g_1) \cap S$, we have to show that $Q$ and $S$ are disjoint.
 
Suppose to the contrary that $Q$ and $S$ are not disjoint. By 1.3, $y_2, y_3, p_2^1, p_1^3 \notin V(Q) \cap V(S)$. As $G$ is cubic, $|V(g_1) \cap S| = 5$ and $V(Q) \cap V(S) = \{p_1^2, p_2^2\}$. Let $1 \le j \le k$ such that $q_j \in V(S)$ and if $k \ge 2$, then $q_1, \dots, q_{j-1} \notin V(S)$. Let $Q_1 = q_0 q_1 \dots q_{j-1} q_j$ and $Q_2 = q_{j+1} \dots q_{k+1}$. By definition, $Q_1$ and $Q_2$ are disjoint and each is internally-disjoint from $S$. By 2.1, $Q_1$ is a $(q_0, p_2^2)$-path, and $Q_2$ is a $(q_{k+1}, p_1^2)$-path. As $|g_1| \le 18$ and $|V(g_1) \cap S| = 5$, we see that $|Q_1| + |Q_2| = |g_1| - 1 \le 17$. By 2.4, it must be that $|Q_1| = |Q_2| = 5$. But then $S \cup Q_1 \cup Q_2 \subseteq G$ contains a 16-cycle; a contradiction.
 
**(2)** For $i = 1, 2, 3$, let $h_i$ denote the face adjacent to $f_i$ so that $E(f_i) \cap E(h_i) = \{p_1^i p_2^i\}$ and suppose that $h_i \ne \{g_1, g_2, g_3\}$. Then $|E(S) \cap E(h_i)| \ge 1$ and $E(h_i) \cap E(S) \subseteq \bigcup_{i=1}^3 \{p_1^i p_2^i\}$. Now suppose to the contrary that for some $1 \le i \le 3$ there exists $1 \le j \ne i \le 3$ so that $p_1^j p_2^j \in E(h_i)$. By symmetry we may assume that $i = 1$ and $j = 2$. By 2.1, there is a $(p_2^1, p_1^2)$-path $Q \subseteq h_1$ internally disjoint from $S$. If $|Q| = 2$ (then $g_2$ is a 3-face) and we get a contradiction to 2.3. If $|Q| \ge 3$ then $\{p_2^1, p_1^2\}$ is a 2-cut in $G$ contradicting 3-connectivity of $G$. $\square$
 
**Lemma 2.6.** Let $1 \le i, j \le 3$ be distinct. If $5 \le |g_i|, |g_j| \le 7$ then $g_i$ and $g_j$ are disjoint.
 
*Proof.* Suppose not. By symmetry, assume that $i = 1, j = 2$. By 1.3, $|V(g_1) \cap V(g_2)| = 2$. Let $k := |V(g_1)| - 3$ and $k' := |V(g_2)| - 3$. Let $Q^1 := q_1 \dots q_k \subseteq g_1$ ($Q^2 = u_1 \dots u_{k'} \subseteq g_2$), such that $y_1 \notin V(Q^1)$ ($y_2 \notin V(Q^2)$), $\{q_1 p_2^3, q_k p_1^1\} \subseteq E(g_1)$ ($\{u_1 p_2^1, u_{k'} p_1^2\} \subseteq E(g_2)$), and for $1 \le i \le k-1$ ($1 \le i \le k'-1$), $q_i q_{i+1} \in E(g_1)$ ($u_i u_{i+1} \in E(g_2)$). By 2.5, $Q^1$ and $Q^2$ are disjoint from $S$ and since $|V(g_1) \cap V(g_2)| = 2$ then $|V(Q^1) \cap V(Q^2)| = 2$.
 
There exist $1 \le l \le k-1$ and $1 \le l' \le k'-1$ such that $q_l = u_{l'+1}$ and $q_{l+1} = u_{l'}$. Then the length of the path $P_1 = p_2^3, q_1, \dots, q_l = u_{l'+1}, u_{l'+2}, \dots, p_1^2$ is at least 6 (for otherwise there is an 8-cycle in $G$). Similarly, the length of the path $P_2 = p_2^1, u_1, \dots, u_{l'} = q_{l+1}, q_{l+2}, \dots, p_1^1$ is at least five. Then $|g_1| + |g_2| = |P_1| + |P_2| + 4 \ge 15$ (where the $+4$ comes from the fact that $y_1, y_2 \notin V(P_1 \cup P_2)$ and that each of $q_l$ and $u_{l'}$ is contained in exactly one of $V(P_1)$ and $V(P_2)$ and in both of $V(g_1)$ and $V(g_2)$), but this is a contradiction since $|g_1|, |g_2| \le 7$. $\square$
 
**Corollary 2.7.** If $5 \le |g_i| \le 7$ ($1 \le i \le 3$) then $|g_{i-1}|, |g_{i+1}| \ge 10$.
 *Proof.* By symmetry, assume $i = 1$ (so $5 \le |g_1| \le 7$) and suppose for a contradiction that $|g_2| \le 9$ (the case $|g_3| \le 9$ is symmetric). Since $G$ has no 4- or 8-cycles (Corollary 2.3(0)), $|g_2| \notin \{4, 8\}$. Since $g_2$ is adjacent to the 6-face $f_1$, which is already adjacent to the 3-face $f$, Corollary 2.3(3) gives $|g_2| \ne 3$. Hence $|g_2| \in \{5, 6, 7, 9\}$.

By Lemma 2.5(1) (as $|g_1|, |g_2| \le 18$), $V(g_1) \cap V(S) = \{p_2^3, y_1, p_1^1\}$ and $V(g_2) \cap V(S) = \{p_2^1, y_2, p_1^2\}$ (in particular $g_1 \ne g_2$). Thus $P_1 := g_1 - y_1$ is a $(p_2^3, p_1^1)$-path of $|g_1| - 2$ edges and $P_2 := g_2 - y_2$ is a $(p_2^1, p_1^2)$-path of $|g_2| - 2$ edges, each internally disjoint from $S$.

* **Case 1: $|g_2| = 9$.** Then $P_2$ has $7$ edges, and combining it with the $9$-edge path $p_2^1 p_1^1 y_1 p_2^3 p_1^3 y_3 x_3 x_2 y_2 p_1^2 \subseteq S$ yields a 16-cycle, contradicting Corollary 2.3(0).

* **Case 2: $5 \le |g_2| \le 7$.** By Lemma 2.6, $g_1$ and $g_2$ are disjoint, so $P_1$ and $P_2$ are vertex-disjoint. Let $s := |g_1| + |g_2| \in \{10, 11, 12, 13, 14\}$. For each $s$, the following vertex-disjoint $(p_1^1, p_2^1)$-path $A \subseteq S$ and $(p_1^2, p_2^3)$-path $B \subseteq S$ satisfy $|E(A)| + |E(B)| = 20 - s$, so $P_1 \cup A \cup P_2 \cup B$ is a simple cycle of length $(s - 4) + (20 - s) = 16$, contradicting Corollary 2.3(0):

| $s = |g_1| + |g_2|$ | Path $A \subseteq S$ ($p_1^1 \to p_2^1$) | Path $B \subseteq S$ ($p_1^2 \to p_2^3$) | $|E(A)| + |E(B)|$ |
| :---: | :--- | :--- | :---: |
| $10$ | $p_1^1 y_1 x_1 x_3 x_2 y_2 p_2^1$ | $p_1^2 p_2^2 y_3 p_1^3 p_2^3$ | $6 + 4 = 10$ |
| $11$ | $p_1^1 y_1 x_1 x_2 y_2 p_2^1$ | $p_1^2 p_2^2 y_3 p_1^3 p_2^3$ | $5 + 4 = 9$ |
| $12$ | $p_1^1 p_2^1$ | $p_1^2 p_2^2 y_3 x_3 x_2 x_1 y_1 p_2^3$ | $1 + 7 = 8$ |
| $13$ | $p_1^1 p_2^1$ | $p_1^2 y_2 x_2 x_3 x_1 y_1 p_2^3$ | $1 + 6 = 7$ |
| $14$ | $p_1^1 p_2^1$ | $p_1^2 y_2 x_2 x_1 y_1 p_2^3$ | $1 + 5 = 6$ |

Hence $|g_2| \ge 10$ (and symmetrically $|g_3| \ge 10$). $\square$

**Lemma 2.8.** Let $f^\ast \in F(G) \setminus \{f, f_1, f_2, f_3\}$ and suppose $|f^\ast| \in \{3, 9\}$. Then $f^\ast$ and $S$ are disjoint.
 
*Proof.* Suppose not. By 2.3(3) and the assumption that $f^\ast \ne f$, we may assume that $|f^\ast| = 9$. We may also assume that $f^\ast \ne g_i$ for $i = 1, 2, 3$. For if $f^\ast = g_1$, say, then by 2.5, $|V(g_1) \cap V(S)| = 3$. Hence, $V(g_1) \cap V(S) = \{p_2^3, y_1, p_1^1\}$, and $C := (S \cup f^\ast) \setminus \{p_2^1, x_2\}$ is a 16-cycle, a contradiction.
 
By 2.5, $|V(f^\ast) \cap V(S)| = 2$, and by symmetry we may assume that $E(f^\ast) \cap E(S) = \{p_1^1 p_2^1\}$. But then $f^\ast \cup f_1 \cup f_2 \subseteq G$ contains a 16-cycle; a contradiction. $\square$
 
**Lemma 2.9.** Let $f_1^\ast, f_2^\ast \in F(G) \setminus \{f, f_1, f_2, f_3\}$ be distinct. Suppose that $|f_1^\ast|, |f_2^\ast| \in \{5, 6\}$ and $S \cap (f_1^\ast \cup f_2^\ast) \ne \emptyset$. Then
1. If $5 \in \{|f_1^\ast|, |f_2^\ast|\}$, then (i) $S$ is disjoint from $f_1^\ast$ or $f_2^\ast$, and (ii) $f_1^\ast$ and $f_2^\ast$ are not adjacent.
2. If $|f_1^\ast| = |f_2^\ast| = 6$ and $f_1^\ast$ and $f_2^\ast$ are adjacent, then $S$ is disjoint from $f_1^\ast$ or $f_2^\ast$.
*Proof.* (1) First observe that (ii) follows from (i) and the assumption that $G$ contains no 16-cycles. For the proof of (i), we assume for a contradiction that $S \cap f_1^\ast \ne \emptyset$ and $S \cap f_2^\ast \ne \emptyset$. Without loss of generality, assume that $|f_1^\ast| = 5$. We may assume that $|f_2^\ast| = 6$. For if $|f_2^\ast| = 5$, then by 2.3(2) and by 2.2(1), the union of $f_1^\ast$ and $f_2^\ast$ and two (appropriate) faces from $\{f_1, f_2, f_3\}$ form a 16-cycle, a contradiction.
 
*Case 1.* Suppose $f_1^\ast = g_i$, for some $1 \le i \le 3$. By symmetry assume that $f_1^\ast = g_1$. By 2.7, $f_2^\ast \notin \{g_2, g_3\}$. Since $S \cap f_2^\ast \ne \emptyset$, $E(S) \cap E(f_2^\ast) \subseteq \{p_1^1 p_2^1, p_1^2 p_2^2, p_1^3 p_2^3\}$. By 2.5, $|V(S) \cap V(f_2^\ast)| = 2$. Hence, there is a unique $1 \le j \le 3$ such that $E(S) \cap E(f_2^\ast) = \{p_1^j p_2^j\}$. If $j \in \{1, 3\}$, say $j = 1$, then $f_1^\ast$ and $f_2^\ast$ are adjacent. But then $(S \cup f_1^\ast \cup f_2^\ast) \setminus \{x_3\} \subseteq G$ contains a 16-cycle, a contradiction. Assume $j = 2$. Let $f_2^\ast := p_1^2 u_1 u_2 u_3 u_4 p_2^2$ and let $Q := f_2^\ast \setminus \{p_1^2, p_2^2\}$. By 2.5, $Q$ and $S$ are disjoint. We may assume that $f_1^\ast$ and $f_2^\ast$ are not disjoint (and hence $|V(f_1^\ast) \cap V(f_2^\ast)| = 2$), for otherwise $(S \cup f_1^\ast \cup f_2^\ast) \setminus \{p_1^3, x_2\} \subseteq G$ is a 16-cycle. By 2.1 and since $|f_1^\ast| = 5$, we have that $p_3^2 u_4 \in E(G)$, $p_3^2 u_3 \in E(G)$ or $p_3^2 u_2 \in E(G)$. But then we easily see that $S \cup f_1^\ast \cup f_2^\ast \subseteq G$ contains an 8-cycle; a contradiction.
 
*Case 2.* Suppose that $f_1^\ast \ne g_i$, for $i = 1, 2, 3$. By the same arguments as in Case (1), we conclude that $f_2^\ast \ne g_i$, for $i = 1, 2, 3$. By symmetry, we may assume that $E(f_1^\ast) \cap E(S) = \{p_1^1 p_2^1\}$ and $E(f_2^\ast) \cap E(S) = \{p_1^2 p_2^2\}$. Let $f_1^\ast := p_1^1 u_1 u_2 u_3 p_2^1$ and $Q_1 := f_1^\ast \setminus \{p_1^1, p_2^1\}$, $f_2^\ast := p_1^2 v_1 v_2 v_3 v_4 p_2^2$ and $Q_2 := f_2^\ast \setminus \{p_1^2, p_2^2\}$. As in Case (1), we see that $f_1^\ast$ and $f_2^\ast$ must be adjacent. By 2.1, we have that $u_1 \in \{v_2, v_3, v_4\}$ or $u_3 \in \{v_1, v_2, v_3\}$. But then, in all cases, we can easily find an 8-cycle in $S \cup f_2^\ast \subseteq G$, a contradiction.
 
**(2)** Assume for a contradiction that $S \cap f_1^\ast \ne \emptyset$ and $S \cap f_2^\ast \ne \emptyset$. By 1.3, $f_1^\ast$ and $f_2^\ast$ share a unique edge $e$. Let $C := y_1 p_1^1 p_2^1 y_2 p_1^2 p_2^2 y_3 p_1^3 p_2^3 y_1$ be the outer 9-cycle of $S$; both $f_1^\ast$ and $f_2^\ast$ lie in the same component of $S^2 \setminus C$.

*Case 1.* Suppose $f_1^\ast$ or $f_2^\ast$ belongs to $\{g_1, g_2, g_3\}$. By symmetry assume $f_1^\ast = g_1$. By 2.7, $f_2^\ast \notin \{g_2, g_3\}$. By 2.5(1), $V(f_1^\ast) \cap V(S) = \{p_2^3, y_1, p_1^1\}$, so write $f_1^\ast = p_2^3 y_1 p_1^1 w_1 w_2 w_3$ with $w_1, w_2, w_3 \notin V(S)$. By 2.5(2), $E(f_2^\ast) \cap E(S) = \{p_1^j p_2^j\}$ for a unique $j \in \{1, 2, 3\}$.

* If $j \in \{1, 3\}$, assume by symmetry $j = 1$. Since $p_1^1$ is cubic, $e = p_1^1 w_1$. By 1.3 and 2.5(2), write $f_2^\ast = p_2^1 p_1^1 w_1 z_1 z_2 z_3$ with $z_1, z_2, z_3 \notin V(S) \cup V(f_1^\ast)$. Then $p_2^3 w_3 w_2 w_1 z_1 z_2 z_3 p_2^1 y_2 p_1^2 p_2^2 y_3 x_3 x_2 x_1 y_1 p_2^3$ is a 16-cycle, contradicting 2.3(0).
* If $j = 2$, write $f_2^\ast = p_1^2 u_1 u_2 u_3 u_4 p_2^2$ with $u_1, \dots, u_4 \notin V(S)$. Then $V(e) \cap V(S) = \emptyset$, so $e = w_a w_{a+1} = u_b u_{b+1}$ for some $a \in \{1, 2\}$ and $b \in \{1, 2, 3\}$. Since $p_1^1, p_1^2, p_2^2, p_2^3$ appear in cyclic order on $C$, planarity (the Jordan Curve Theorem) forbids $w_a = u_{b+1}$ and $w_{a+1} = u_b$, forcing $w_a = u_b$ and $w_{a+1} = u_{b+1}$. Then $P_1 := p_1^1 \dots w_a (= u_b) \dots p_1^2$ and $P_2 := p_2^2 \dots u_{b+1} (= w_{a+1}) \dots p_2^3$ are internally disjoint from $S$ with $|P_1| = a + b + 1$ and $|P_2| = 8 - a - b$. By 2.4, $|P_1|, |P_2| \ge 5$, contradicting $|P_1| + |P_2| = 9$.

*Case 2.* Suppose $f_1^\ast, f_2^\ast \notin \{g_1, g_2, g_3\}$. By 2.5(2), $f_1^\ast$ and $f_2^\ast$ share distinct edges of $\{p_1^1 p_2^1, p_1^2 p_2^2, p_1^3 p_2^3\}$ with $S$; by symmetry assume $E(f_1^\ast) \cap E(S) = \{p_1^1 p_2^1\}$ and $E(f_2^\ast) \cap E(S) = \{p_1^2 p_2^2\}$. Write $f_1^\ast = p_1^1 u_1 u_2 u_3 u_4 p_2^1$ and $f_2^\ast = p_1^2 v_1 v_2 v_3 v_4 p_2^2$ with $u_i, v_i \notin V(S)$. Then $e = u_a u_{a+1} = v_b v_{b+1}$ for some $a, b \in \{1, 2, 3\}$. Since $p_1^1, p_2^1, p_1^2, p_2^2$ appear in cyclic order on $C$, planarity forces $u_a = v_{b+1}$ and $u_{a+1} = v_b$. By 1.3, $Q_1 := p_1^1 \dots u_a u_{a+1} (= v_b) \dots p_1^2$ and $Q_2 := p_2^1 \dots u_{a+1} u_a (= v_{b+1}) \dots p_2^2$ are simple paths internally disjoint from $S$, with $|Q_1| = a + b + 2$ and $|Q_2| = 10 - a - b$. By 2.4, $|Q_1|, |Q_2| \in \{5\} \cup [13, \infty)$, so $|Q_1| + |Q_2| \in \{10\} \cup [18, \infty)$, contradicting $|Q_1| + |Q_2| = 12$. $\square$
 
**Lemma 2.10.** Suppose $|g_i| \in \{17, 18\}$ (for some $1 \le i \le 3$). Suppose also that there exist $f', f'' \in F(G) \setminus \{f, f_1, f_2, f_3\}$ such that $|f'| \in \{5, 6\}$, $|f''| = 3$, $f', f''$ and $g_i$ are pairwise adjacent. If $(S \cap g_i) \cap (f' \cup f'') = \emptyset$, then $S \cap (f' \cup f'') = \emptyset$.
 
*Proof.* For suppose not. By symmetry assume that $g_i = g_1$. By 2.5(1), $V(g_1) \cap V(S) = \{p_1^1, y_1, p_2^3\}$. Let $k := |V(g_1)| - 3$. Let $Q := q_1 \dots q_k \subseteq g_1$ such that $y_1 \notin V(Q)$, $\{q_1 p_2^3, q_k p_1^1\} \subseteq E(g_1)$ and for $1 \le i \le k-1$, $q_i q_{i+1} \in E(g_1)$. Let $1 \le r < l \le k$ such that $V(g_1) \cap V(f'') = \{q_r, q_l\}$. Let $v \in V(f'') \setminus \{q_r, q_l\}$. Clearly, $S \cap f'' = \emptyset$. As $f'$ is adjacent to $g_1$ and $f''$, then by symmetry, we may assume that $V(g_1) \cap V(f') = \{q_l, q_{l+1}\}$. Hence (as $S \cap f'' = \emptyset$ but $S \cap (f' \cup f'') \ne \emptyset$), $S \cap f' \ne \emptyset$. Let $Q_1^\ast := p_2^3 q_1 \dots q_r \subseteq g_1$ and $Q_2^\ast := q_{l+1} \dots q_k p_1^1 \subseteq g_1$.
 
Next we show that $f' \notin \{g_2, g_3\}$. If $f' = g_2$, then by 2.5, $V(S) \cap V(f') = \{p_1^2, y_2, p_2^1\}$. Hence, it can only be that $|f'| = 6$. By 2.1, $p_2^1 q_{l+1} \in E(G)$. Also $l + 1 \ne k$ (for otherwise $G[f \cup f_1 \cup q_k]$ contains an 8-cycle). Hence, $|Q_2^\ast| \ge 3$; but then $\{p_1^1, q_{l+1}\}$ is a 2-cut in $G$; a contradiction. Similarly, if $f' = g_3$ then as above $V(S) \cap V(f') = \{p_2^2, y_3, p_1^3\}$ and $|f'| = 6$. By 2.1, $v p_1^3 \in E(G)$. By 2.3(0), $r \ne 1$ but then $\{p_2^3, q_r\}$ is a 2-cut in $G$; a contradiction.
 
So assume that $f' \notin \{g_2, g_3\}$. As $(S \cap g_1) \cap (f' \cup f'') = \emptyset$, then $V(f') \cap V(S) = \{p_1^2, p_2^2\}$. By 2.1, there are disjoint paths $Q_1, Q_2$, internally-disjoint from $S$, such that $V(Q_1), V(Q_2) \subseteq V(f')$, $Q_1$ is a $(v, p_2^2)$-path, and $Q_2$ is a $(q_{l+1}, p_1^2)$-path. As $5 \le |f'| \le 6$ and $l \notin V(Q_1 \cup Q_2)$, $|Q_1| + |Q_2| \le 5$. Hence, $|Q_1| = 2$ or $|Q_2| = 2$.
 
We shall assume that $|Q_1| = 2$ (as the case that $|Q_2| = 2$ and thus $p_1^2 q_{l+1} \in E(G)$ follows through similar arguments). Hence we have that $p_2^2 v \in E(G)$ and $2 \le |Q_2| \le 3$. Now, using 2.3(0), it is easily verified (even regardless of the exact value of $|Q_2|$), that $|Q_2^\ast| \notin \{2, \dots, 10\}$. As $|g_1| \in \{17, 18\}$, and $y_1, q_l \notin V(Q_1^\ast) \cup V(Q_2^\ast)$, then $|Q_1^\ast| + |Q_2^\ast| \le 16$. Hence, we conclude that $2 \le |Q_1^\ast| \le 6$. But then (for each possible value of $|Q_1^\ast|$) it is easy to find an 8- or 16-cycle; a contradiction. $\square$
 
#### 2.1.2 Properties of a 3-face adjacent to two 6-faces and a 9-face
 
Next we assume that $f$ is adjacent to two 6-faces and a 9-face.
 
**Lemma 2.11.** Let $f^\ast \in F(G) \setminus \{f, f_1, f_2, f_3\}$ such that $|f^\ast| \in \{5, 6, 9\}$. Then, $S$ and $f^\ast$ are disjoint, unless $|f^\ast| = 9$ and $f^\ast$ and $f$ are semi-adjacent so that the edge with one end in $V(f)$ and one end in $V(f^\ast)$ is common to the two 6-faces.
 
*Proof.* Suppose not. By symmetry assume that $|f_1| = |f_2| = 6$ and $|f_3| = 9$.
 
*Case 1.* Suppose $f^\ast = g_i$, for some $i$, $1 \le i \le 3$. Then either $f^\ast = g_2$ or $f^\ast \in \{g_1, g_3\}$. We shall consider the former case as the latter follows by similar arguments. Suppose then that $f^\ast = g_2$. Let $k := |V(g_2)| - 3$. Put $q_0 = p_2^1$, $q_{k+1} := p_1^2$ and $q_{k+2} := y_2$. Let $Q := q_1 q_2 \dots q_k \subseteq g_2$ such that $q_i q_{i+1} \in E(g_2)$, for $i = 0, \dots, k$. We may assume that $|V(S) \cap V(f^\ast)| > 3$. For otherwise, if $|f^\ast| = 9$ the claim follows, and if $|f^\ast| \in \{5, 6\}$, then $S \cup f^\ast$ contains a 16-cycle, a contradiction. By 1.3, we see that $y_1, y_3, p_1^1, p_2^2 \notin V(Q) \cap V(S)$ and conclude that $|V(Q) \cap V(S)| = 2$. By 2.3(5), we may assume that $|g_2| \in \{5, 6\}$. By 2.3(0), neither $p_2^1$ nor $p_1^2$ is adjacent to any of $p_1^3, \dots, p_5^3$. Hence, $|V(Q) \cap S| = |V(Q) \cap V(f_3)| \le 1$, a contradiction.
 
*Case 2.* Suppose $f^\ast \ne g_i$, for $i = 1, 2, 3$.
 
*Case 2.1.* Suppose $V(f^\ast) \cap V(f_3) \ne \emptyset$. As by Case (1), $f^\ast \ne g_i$ for $i = 1, 2, 3$, then $E(f^\ast) \cap E(f_3) = \{p_r^3 p_l^3\}$, for some $1 \le r < l \le 5$. By 2.3(5), we may assume that $|f^\ast| \in \{5, 6\}$. We see that $f^\ast$ is disjoint from $f_1$ or $f_2$. For otherwise, by Case (1), $\{p_1^1, p_2^1, p_1^2, p_2^2, p_r^3, p_l^3\} \subseteq V(f^\ast)$. By 2.2, $|f^\ast| \ne 5$, and if $|f^\ast| = 6$, then by 2.1, $p_2^1 p_1^2 \in E(G)$, contradicting 2.3(3).
 
Next we show that $f^\ast$ is disjoint from $f_1$ and $f_2$. For suppose not. By symmetry, assume that $V(f^\ast) \cap V(f_1) \ne \emptyset$ and $V(f^\ast) \cap V(f_2) = \emptyset$. Now, if $|f^\ast| = 5$, then by 2.2(1), $G[f_2 \cup f_3 \cup f^\ast]$ contains a 16-cycle. If $|f^\ast| = 6$ then $G[f \cup f_3 \cup f_2 \cup f^\ast] \setminus \{x_3\}$ is a 16-cycle. Both cases lead to a contradiction. Hence we may assume that $f^\ast$ is disjoint from $f_1$ and $f_2$. But then as $|f^\ast| \in \{5, 6\}$, $S \cup f^\ast \subseteq G$ contains a 16-cycle, a contradiction.
 
*Case 2.2.* Suppose $V(f^\ast) \cap V(f_3) = \emptyset$. By Case (1) and 2.2(1), we may assume that $V(f^\ast) \cap V(f_1) \ne \emptyset$ and $V(f^\ast) \cap V(f_2) \ne \emptyset$. Let $k := |V(f^\ast)| - 4$. By Case (1), and 2.1, there are disjoint paths $Q_1, Q_2 \subseteq V(f^\ast)$, internally-disjoint from $S$, such that $Q_1$ is a $(p_2^1, p_1^2)$-path, and $Q_2$ is a $(p_1^1, p_2^2)$-path. As $|f^\ast| \le 9$, $|Q_1| + |Q_2| \le 9$. By 2.3(0), $|Q_1| \ge 4$. Hence, $|Q_2| \le 5$. But then we easily find an 8-cycle in $S \cup f^\ast \subseteq G$; a contradiction. $\square$
 
### 2.2 Properties of a 5-face not adjacent to a 3-face
 
Let $f \in F(G)$ be a 5-face, which is not adjacent to a 3-face. Let $x_1, x_2, x_3, x_4, x_5$ be the vertices of $f$ in a cyclic ordering. Let $y_i$, $1 \le i \le 5$, be the neighbor of $x_i$ other than $x_{i-1}$ and $x_{i+1}$ (throughout $x_0 := x_5$, $x_6 := x_1$, $y_0 := y_5$, and $y_6 := y_1$).
 
**Lemma 2.12.** For distinct $1 \le i, j \le 5$, $y_i \ne y_j$.
 
*Proof.* For suppose not. Without loss of generality assume that $i < j$. If $j \ne i + 1$, then $G$ contains a 4-cycle. If $j = i + 1$, then as $f$ is not adjacent to a 3-face, it must be that $\operatorname{int}(C) = \{x_i, x_{i+1}, y_i\} \ne \emptyset$, but then $y_i$ is a cut-vertex. In both cases we obtain a contradiction to the definition of $G$. $\square$
 
Let $f_i \in F(G) \setminus \{f\}$ ($i = 1, \dots, 5$) such that $f_i$ is incident to $x_i x_{i+1}$. Suppose $f_i = x_i y_i p_1^i p_2^i \dots p_{|f_i|-4}^i y_{i+1} x_{i+1}$ and let $P^i = p_1^i p_2^i \dots p_{|f_i|-4}^i$. By 2.3(0,2), $|P^i| \ge 2$ ($i = 1, \dots, 5$).
 
**Lemma 2.13.** Let $i$ and $j$ be distinct, $1 \le i, j \le 5$, and assume that $j \ne i + 1$ and $j \ne i - 1$. If $|f_i| = |f_j| = 6$, then $f_i$ and $f_j$ are disjoint.
 
*Proof.* By symmetry assume that $i = 1$ and $j = 3$. Let $S = V(f) \cup \{y_1, \dots, y_5\} \cup V(P^1)$. By 2.12, $|S| \ge 10$. Next we show that $|S| = 12$. As $f_1$ is adjacent to $f, f_2$ and $f_5$, then $V(P^1) \cap (V(f) \cup \{y_3, y_5\}) = \emptyset$. Now, if $|S| < 12$ then $V(P^1) \cap \{y_4\} \ne \emptyset$ and $p_1^1 = y_4$ or $p_2^1 = y_4$, and by symmetry we may assume that $p_2^1 = y_4$.
 
Let $C := x_2 y_2 y_4 x_4 x_3$. By symmetry we may assume that $y_3 \in \operatorname{int}(C)$. If $(\Gamma(y_2) \cup \Gamma(y_4)) \cap \operatorname{ext}(C) = \emptyset$, then $\{x_1, x_5\}$ is a 2-cut in $G$, separating $y_3$ and $y_1$. If $(\Gamma(y_2) \cup \Gamma(y_4)) \cap \operatorname{int}(C) = \emptyset$, then $x_3$ is a cut-vertex in $G$, separating $y_3$ and $y_1$. Hence we have that $\Gamma(y_2) \cap \operatorname{int}(C) = \emptyset$ and $\Gamma(y_4) \cap \operatorname{int}(C) \ne \emptyset$ or $\Gamma(y_4) \cap \operatorname{int}(C) = \emptyset$ and $\Gamma(y_2) \cap \operatorname{int}(C) \ne \emptyset$. In the former case, $\{x_3, y_4\}$ is a 2-cut in $G$ separating $y_3$ and $y_1$; and in the latter case, $\{x_3, y_2\}$ is a 2-cut in $G$ separating $y_3$ and $y_1$. Hence $|S| = 12$.
 
Now, let $v \in S \setminus \{y_4, x_4\}$. We see that $y_4 v \notin E(G)$. For if $y_4 v \in E(G)$, then by 2.12, $v \notin V(f) \setminus \{x_4\}$, and by 2.3(0), $v \cap \{y_3, y_5\} = \emptyset$. Hence, it must be that $v \in \{y_1, p_1^1, p_2^1, y_2\}$ but then it is easily seen that $G$ contains an 8-cycle.
 
Hence we have shown that $V(f_1) \cap \{p_2^3\} = \emptyset$, and together with the fact that $|S| = 12$ we conclude that $V(f_1) \cap \{y_4, y_3, p_2^3\} = \emptyset$. Hence $|V(f_1) \cap V(f_3)| \le 1$, and by 1.3, $f_1$ and $f_3$ are disjoint. $\square$
 
**Lemma 2.14.** Suppose that $|f_i| \ge 6$ (for some $1 \le i \le 5$). If $f$ is a $(6, 6, 6, 6, |f_i|)$-face, then $|f_i| = 6$ or $|f_i| \ge 10$.
 
*Proof.* By symmetry assume that $f_i = f_1$ (and then $|f_j| = 6$ for $j = 2, \dots, 5$). Now, assume for a contradiction that $7 \le |f_1| \le 9$. Clearly, $|f_1| \ne 8$. Let $S = f \cup \bigcup_{i=2}^5 f_i$. By 2.13, $|V(S)| = 18$. It must be that $f_1$ is adjacent both to $f_3$ and $f_4$ for otherwise one of $f_1 \cup f \cup f_3$ or $f_1 \cup f \cup f_4$ (if $|f_1| = 9$) or one of $f \cup f_1 \cup f_2 \cup f_4$ or $f \cup f_1 \cup f_3 \cup f_5$ (if $|f_1| = 7$) contains a 16-cycle. Hence, $f_1$ is semi-adjacent to $f$ via the edge $x_4 y_4$. Let $Q_1 \subseteq f_1$ (resp., $Q_2 \subseteq f_1$) be the $p_1^1 y_5$-path (resp., $p_2^3 y_2$-path) on $f_1$. Since $|f_1| \le 9$ there exists $1 \le i \le 2$ so that $|Q_i| \le 4$. But then it is easily seen that $Q_i \cup S$ contains an 8-cycle; a contradiction. $\square$
 
**Lemma 2.15.** Suppose $|f_i| = 6$ (for $i = 1, \dots, 5$). Let $g_i$ be the face incident to $y_i$, other than $f_{i-1}$ and $f_{i+1}$ (that is $\{g_1, \dots, g_5\}$ is the set of semi-adjacent faces of $f$). Then, $|g_j| \ge 10$, for $1 \le j \le 5$.
 
---
## 3. Chains and Clusters
 
Let $f \in F(G)$ be a $k$-face. Let $x_1, \dots, x_k \in V(f)$ be the vertices of $f$ in a cyclic clockwise ordering. Let $1 \le l < k$, and let $\{f_1, \dots, f_l\} \subseteq \Gamma_G(f)$. By 1.3, $|E(f) \cap E(f_i)| = 1$, for $i = 1, \dots, l$. Let
$$A = \{e \in E(f) : \text{there exists } 1 \le i \le l \text{ with } E(f) \cap E(f_i) = e\}.$$
We say that the faces $f_1, \dots, f_l$ are consecutive on $f$, if $G[A]$ is a connected path (note that since $l < k$, $G[A]$ cannot be a cycle).
 
If $f_1, \dots, f_l$ are consecutive on $f$, we write $f_1 <_f f_2 <_f \dots <_f f_l$, if when traversing the edges of $f$ in a clockwise order starting from $E(f_1) \cap E(f)$, $E(f_i) \cap E(f)$ is met before $E(f_{i+1}) \cap E(f)$, for $i = 1, \dots, l - 1$.
 
Now, suppose $c := \{f_1, \dots, f_l\}$ is a set of consecutive faces on $f$. We say that $c$ is a chain of $f$, if for every $1 \le i < j \le l$ with $j \ne i + 1$, we have that $f_i$ and $f_j$ are disjoint unless $j = i + 2$ and $f_{i+1}$ is a 3-face (and then $f_i$ and $f_j$ share an edge in common).
 
**Lemma 3.1.** Let $c := \{f_1, \dots, f_l\}$, $1 \le l \le k - 2$, $f_1 <_f \dots <_f f_l$ be a chain of $f$. Let $g \in F(G) \setminus (\{f\} \cup c)$ be a 3-face, and suppose that $g$ and $f_i$ are consecutive on $f$, for some $i \in \{1, l\}$. Then, $c' = f_1 \cup \dots \cup f_l \cup g$ is a chain of $f$.
 
*Proof.* By symmetry we may assume that $i = l$. Without loss of generality, we may assume that $E(f_j) \cap E(f) = \{x_j x_{j+1}\}$, $1 \le j \le l$, and then $E(g) \cap E(f) = \{x_l x_{l+1}\}$. It suffices to show that for $j = 1, \dots, l - 1$, $f_j$ and $g$ are disjoint. Indeed, if $V(f_j) \cap V(g) \ne \emptyset$ ($1 \le j \le l - 1$) then $f_j$ is adjacent to $g$, and hence, as $g$ is a 3-face, also adjacent to $f$ on the edge $x_{l+1} x_{l+2}$. But then $\{x_j x_{j+1}, x_{l+1} x_{l+2}\} \subseteq E(f_j) \cap E(f)$, contradicting 1.3. $\square$
 
**Lemma 3.2.** Let $c := \{f_1, \dots, f_l\} \subseteq \Gamma_G(f)$, $1 \le l \le k - 1$, $f_1 <_f \dots <_f f_l$, be a set of consecutive faces on $f$. Then $c$ is a chain of $f$, if one of the following conditions holds:
1. $l \le 2$.
2. $l = 3$ and $(|f_1|, |f_2|, |f_3|) \overleftrightarrow{\in} \{(6, 6, 5), (6, 5, 6)\}$.
3. $l = 4$ and $(|f_1|, |f_2|, |f_3|, |f_4|) \overleftrightarrow{\in} \{(6, 3, 6, 5), (6, 3, 6, 6)\}$.
4. $l = 5$ and $(|f_1|, |f_2|, |f_3|, |f_4|, |f_5|) \overleftrightarrow{\in} \{(5, 6, 3, 6, 5), (5, 6, 3, 6, 6), (6, 3, 6, 5, 6), (6, 6, 3, 6, 6)\}$.
5. $l = 6$ and $(|f_1|, |f_2|, |f_3|, |f_4|, |f_5|, |f_6|) \overleftrightarrow{\in} \{(6, 3, 6, 6, 3, 6)\}$.
*(The notation $A \overleftrightarrow{\in} B$ means that either $A$ is in $B$, or the reversal of $A$ is in $B$, so that $(1, 2) \overleftrightarrow{\in} \{(2, 1)\}$.)*
 
*Proof.* By symmetry (reversing the order if necessary), assume each tuple appears in the listed order and $E(f_i) \cap E(f) = \{x_i x_{i+1}\}$ for $1 \le i \le l$. Since $l \le k - 1$, the vertices $x_1, \dots, x_{l+1}$ are distinct. Orient each face boundary $\partial f_i$ so that $f_i$ lies on its left; since $f$ lies to the right of $x_1 \to \dots \to x_{l+1}$, each $\partial f_i$ traverses $x_i \to x_{i+1}$ forward, and any shared edge $e \in E(f_i) \cap E(f_j)$ ($i \ne j$) is traversed in opposite directions by $\partial f_i$ and $\partial f_j$. By Lemma 1.3, two distinct faces intersecting at a vertex share a unique edge, and every contradiction below violates Corollary 2.3(0) (no 4- or 8-cycles).

**(1)** Vacuous for $l \le 2$ (no pair $1 \le i < j \le l$ satisfies $j \ne i + 1$).

**(2)** It suffices to show $f_1 \cap f_3 = \emptyset$. Suppose $E(f_1) \cap E(f_3) = \{e\}$. Write $\partial f_1 = x_1 x_2 u_4 u_3 u_2 u_1 x_1$. Since $x_1, x_2 \in V(f) \setminus \{x_3, x_4\}$ and $u_4 \in V(f_2) \setminus V(f_3)$, Lemma 1.3 forces $e \in \{u_1 u_2, u_2 u_3\}$, traversed $u_1 \to u_2$ or $u_2 \to u_3$ along $\partial f_3$.
* **$(6, 6, 5)$:** Let $\partial f_2 = x_2 x_3 u_7 u_6 u_5 u_4 x_2$. Since $|f_3| = 5$, $\partial f_3$ has no other vertices:
  * $e = u_2 u_3 \implies x_4 u_2 \in E(f_3)$, giving 8-cycle $x_4 x_3 u_7 u_6 u_5 u_4 u_3 u_2 x_4$.
  * $e = u_1 u_2 \implies u_2 u_7 \in E(f_3)$, giving 8-cycle $u_7 u_6 u_5 u_4 x_2 x_1 u_1 u_2 u_7$.
* **$(6, 5, 6)$:** Let $\partial f_2 = x_2 x_3 u_6 u_5 u_4 x_2$ and $\partial f_3 = x_3 x_4 w_1 w_2 w_3 u_6 x_3$. Then $e \in \{w_1 w_2, w_2 w_3\}$:
  * $e = u_2 u_3 = w_2 w_3 \implies u_3 u_6 \in E(f_3)$, giving 4-cycle $u_6 u_5 u_4 u_3 u_6$.
  * $e = u_1 u_2 = w_2 w_3 \implies x_4 w_1, w_1 u_1 \in E(f_3)$, giving 8-cycle $x_4 x_3 x_2 u_4 u_3 u_2 u_1 w_1 x_4$.
  * $e = u_2 u_3 = w_1 w_2 \implies u_3 w_3, w_3 u_6 \in E(f_3)$, giving 8-cycle $x_1 x_2 x_3 u_6 w_3 u_3 u_2 u_1 x_1$.
  * $e = u_1 u_2 = w_1 w_2 \implies x_4 u_1 \in E(f_3)$, giving 8-cycle $x_4 x_3 u_6 u_5 u_4 x_2 x_1 u_1 x_4$.

**(3) $(6, 3, 6, 5)$ and $(6, 3, 6, 6)$.** Since $|f_2| = 3$, $f_1$ and $f_3$ share an edge; by (1) and Lemma 3.1, $\{f_2, f_3, f_4\}$ is a chain, so $f_2 \cap f_4 = \emptyset$. Only $f_1 \cap f_4 = \emptyset$ remains. Write $\partial f_1 = x_1 x_2 y u_3 u_2 u_1 x_1$, $\partial f_2 = x_2 x_3 y x_2$, and $\partial f_3 = x_3 x_4 v_2 v_1 u_3 y x_3$. Suppose $E(f_1) \cap E(f_4) = \{e\}$. Since $x_1, x_2 \notin V(f_4)$ and $y, u_3 \in V(f_3) \setminus \{x_4, v_2\}$, the only option is $e = u_1 u_2$, traversed $u_1 \to u_2$ on $\partial f_4$:
* If $u_2 v_2 \in E(f_4)$ (forced when $|f_4| = 5$, and one of two placements when $|f_4| = 6$), $v_2 v_1 u_3 u_2 v_2$ is a 4-cycle.
* Otherwise $|f_4| = 6$ with $\partial f_4 = x_4 x_5 u_1 u_2 w v_2 x_4$, giving 8-cycle $v_2 w u_2 u_1 x_1 x_2 x_3 x_4 v_2$.

**(4)** In every case, $\{f_1, f_2, f_3, f_4\}$ and $\{f_2, f_3, f_4, f_5\}$ are chains by (2), (3), and Lemma 3.1 (for $(3, 6, 5, 6)$ in $(6, 3, 6, 5, 6)$). Thus only $f_1 \cap f_5 = \emptyset$ remains. Suppose $E(f_1) \cap E(f_5) = \{e\}$:
* **$(5, 6, 3, 6, 5)$:** Impossible by Corollary 2.3(2) (no two 5-faces are adjacent).
* **$(5, 6, 3, 6, 6)$:** Write $\partial f_1 = x_1 x_2 a_2 a_1 a_0 x_1$, $\partial f_3 = x_3 x_4 y x_3$, and $\partial f_5 = x_5 x_6 c_1 c_2 c_3 b_1 x_5$. Since $x_1, x_2 \notin V(f_5)$ and $a_2 \in V(f_2)$ ($f_2 \cap f_5 = \emptyset$), $e = a_0 a_1 \in \{c_1 c_2, c_2 c_3\}$:
  * $e = c_1 c_2 \implies x_6 a_0 \in E(f_5)$, giving 8-cycle $x_1 x_2 x_3 y x_4 x_5 x_6 a_0 x_1$.
  * $e = c_2 c_3 \implies x_6 c_1, c_1 a_0 \in E(f_5)$, giving 8-cycle $x_1 x_2 x_3 x_4 x_5 x_6 c_1 a_0 x_1$.
* **$(6, 3, 6, 5, 6)$:** Write $\partial f_1 = x_1 x_2 y u a_2 a_1 x_1$, $\partial f_2 = x_2 x_3 y x_2$, and $\partial f_5 = x_5 x_6 d_1 d_2 d_3 c_2 x_5$. Since $x_1, x_2 \notin V(f_5)$ and $y, u \in V(f_3)$ ($f_3 \cap f_5 = \emptyset$), $e = a_1 a_2 \in \{d_1 d_2, d_2 d_3\}$:
  * $e = d_1 d_2 \implies x_6 a_1 \in E(f_5)$, giving 8-cycle $x_1 x_2 y x_3 x_4 x_5 x_6 a_1 x_1$.
  * $e = d_2 d_3 \implies x_6 d_1, d_1 a_1 \in E(f_5)$, giving 8-cycle $x_1 x_2 x_3 x_4 x_5 x_6 d_1 a_1 x_1$.
* **$(6, 6, 3, 6, 6)$:** Write $\partial f_1 = x_1 x_2 a_4 a_3 a_2 a_1 x_1$, $\partial f_2 = x_2 x_3 y u a_5 a_4 x_2$, $\partial f_3 = x_3 x_4 y x_3$, $\partial f_4 = x_4 x_5 b_1 b_2 u y x_4$, and $\partial f_5 = x_5 x_6 c_1 c_2 c_3 b_1 x_5$. Since $x_1, x_2, a_4 \notin V(f_5)$, $e \in \{a_1 a_2, a_2 a_3\}$ and $e \in \{c_1 c_2, c_2 c_3\}$:
  * $e = a_1 a_2 = c_1 c_2$: 8-cycle $x_1 x_2 x_3 y x_4 x_5 x_6 a_1 x_1$.
  * $e = a_1 a_2 = c_2 c_3$: 8-cycle $x_1 x_2 x_3 x_4 x_5 x_6 c_1 a_1 x_1$.
  * $e = a_2 a_3 = c_1 c_2$: 8-cycle $x_1 x_2 x_3 x_4 x_5 x_6 a_2 a_1 x_1$.
  * $e = a_2 a_3 = c_2 c_3 \implies a_3 b_1 \in E(f_5)$: 8-cycle $a_3 a_4 x_2 x_3 y u b_2 b_1 a_3$.

**(5) $(6, 3, 6, 6, 3, 6)$.** By (3) and Lemma 3.1, both $\{f_1, \dots, f_5\}$ and $\{f_2, \dots, f_6\}$ are chains, so only $f_1 \cap f_6 = \emptyset$ remains. Write $\partial f_1 = x_1 x_2 y_1 u_1 a_2 a_1 x_1$ and $\partial f_6 = x_6 x_7 b_1 b_2 u_2 y_2 x_6$. Suppose $E(f_1) \cap E(f_6) = \{e\}$. Since $x_1, x_2 \notin V(f_6)$ and $y_1, u_1 \in V(f_3)$ ($f_3 \cap f_6 = \emptyset$), $e = a_1 a_2$; symmetrically $e = b_1 b_2$. Opposite orientation forces $b_1 = a_1$, so $x_7 a_1 \in E(f_6)$, giving 8-cycle $x_1 x_2 x_3 x_4 x_5 x_6 x_7 a_1 x_1$. $\square$

**Corollary 3.3.** Let $f_1, \dots, f_l$, $1 \le l \le k - 1$, $f_1 <_f \dots <_f f_l$, be a set of consecutive faces on $f$. Then,
$$(|f_1|, \dots, |f_l|) \notin \{(5, 6, 3, 6, 6), (5, 6, 3, 6, 5), (6, 3, 6, 5, 6), (6, 3, 6, 6, 3, 6)\}.$$
 
### 3.1 Partition into clusters
 
We start by defining two sets, $\mathfrak{S}_S$ and $\mathfrak{S}_C$, of plane graphs which are depicted in Figures 2 and 3. Set $\mathfrak{S}_{\text{all}} := \mathfrak{S}_S \cup \mathfrak{S}_C$.
 
$$\begin{aligned}
\mathfrak{S}_S = \{ &(3), (3, 5), (5), (3, 5, 3), (6, 3, 6), (6, 3, 6, 5), (3, 6, 6, 3), \\
&(3, 5, 6, 3), (6, 3, 6, 6, 3), (6, 3, 6, 5, 3), (3, 6), (3, 6, 5), (9, 3, 5, 3), (3, 9, 3, 5, 3), \\
&(3, 9, 3, 5), (5, 3, 9, 3, 5), (3, 6, 6, 3, 6, 6, 3), (3, 6, 5, 6, 3), (9, 3, 6), (3, 9, 3, 6) \}
\end{aligned}$$
 
$$\begin{aligned}
\mathfrak{S}_C = \{ &(3, 5^3), (6^{\underline{3}}6), (6^{\underline{3}}6, 5), (6^{\underline{3}}6, 5, 3), (6^{656}6), (6^6 5^6 6), (6^{\underline{3}}6, 6, 3), \\
&(9, 3, 5^3), (3, 9, 3, 5^3), (5, 9, 3, 5^3), (5, 3, 9, 3, 5^3), (5^3, 3, 9, 3, 5^3), (9, 5^3, 3), \\
&(3, 9, 5^3, 3), (5^3, 3, 9, 5, 9, 3, 5^3), (6^{\underline{9}}6) \}
\end{aligned}$$
 
It will be convenient to partition $\mathfrak{S}_C$ into the following sets:
- $\mathfrak{S}_C^3 = \{(3, 5^3)\}$
- $\mathfrak{S}_C^5 = \{(6^{656}6), (6^6 5^6 6)\}$
- $\mathfrak{S}_C^6 = \{(6^{\underline{3}}6), (6^{\underline{3}}6, 5), (6^{\underline{3}}6, 5, 3), (6^{\underline{3}}6, 6, 3)\}$
- $\mathfrak{S}_C^{6^\ast} = \{(6^{\underline{9}}6)\}$
- $\mathfrak{S}_C^9 = \{(9, 3, 5^3), (3, 9, 3, 5^3), (5, 9, 3, 5^3), (5, 3, 9, 3, 5^3), (5^3, 3, 9, 3, 5^3), (9, 5^3, 3), (3, 9, 5^3, 3), (5^3, 3, 9, 5, 9, 3, 5^3)\}$

Next three additional subsets of $\mathfrak{S}_{\text{all}}$ are defined:
$$\mathfrak{S}^9 = \{(9, 3, 5, 3), (3, 9, 3, 5, 3), (3, 9, 3, 5), (5, 3, 9, 3, 5), (9, 3, 6), (3, 9, 3, 6)\} \cup \mathfrak{S}_C^9$$
$$\mathfrak{S}_F = \mathfrak{S}_{\text{all}} \setminus \{(5), (6^{\underline{3}}6), (6^{\underline{3}}6, 5), (6^{\underline{9}}6), (6^{656}6), (6^6 5^6 6)\}$$
$$\mathfrak{S}_P = \mathfrak{S}_{\text{all}} \setminus \{(5), (6^{\underline{3}}6), (6^{\underline{3}}6, 5), (6^{\underline{9}}6), (6^{656}6), (6^6 5^6 6), (3, 6), (3, 6, 5)\}$$
 
Note that $\mathfrak{S}_P \subseteq \mathfrak{S}_F$ and $\mathfrak{S}_F \setminus \mathfrak{S}_P = \{(3, 6), (3, 6, 5)\}$.
 
For each $X \in \mathfrak{S}_{\text{all}}$ we define a unique path $P(X) \subseteq X$. The paths are depicted in bold in Figures 2 and 3 of the original paper, and are tabulated below:
 
> **Notation note for the composite configurations** (transcriber's note, checked against the drawings of Figure 3).
> The sets $\mathfrak{S}_C^3, \mathfrak{S}_C^5, \mathfrak{S}_C^6, \mathfrak{S}_C^{6^\ast}, \mathfrak{S}_C^9$ are the composite configurations; a face written as a superscript or in an upper row lies above the base path $P(X)$.
>
> 1. **$5^3$.** A $5$-face on $P(X)$ with a $3$-face (the *ear*) glued along one roof edge of the $5$-face. The ear is not adjacent to $P(X)$. In several types the ear also shares an edge with the neighbouring $9$-face; the exact adjacencies are listed in §8.3.
> 2. **$6^{\underline{3}}6$ and $6^{\underline{9}}6$ (raw text `6 63 6`, `6 93 6`).** Two $6$-faces on $P(X)$ with a $3$-face between them whose apex is off $P(X)$, and one more face above the $3$-face: a $6$-face for $\underline{3}$, a $9$-face for $\underline{9}$.
> 3. **$6^{656}6$ and $6^6 5^6 6$ (raw text `66 65 66`, `66566`).** Two-layer configurations of $5$- and $6$-faces. The assignment of the two names to the two drawings is inferred (see §8.1).
> 4. **Path $P(X)$.** In all of these the bold path lies on the bottom base of the lowest layer.
 
### Reference Table for Configurations $X$ and Distinguished Paths $P(X)$
 
> **Transcriber's note.** The counts below were regenerated from drawing code that reproduces Figures 2 and 3 and passes planarity, maximum-degree-3 and face-size checks (see §8). They replace an earlier hand-typed table. For Figure 2 all 20 values are unchanged; for Figure 3, eight of the sixteen values were corrected (six types with $5^3$ and both two-layer types in $\mathfrak{S}_C^5$).
 
In every configuration $X = (f_1; \dots; f_m)$ of Figure 2 the bold path $P(X)$ is the horizontal base path with $m$ edges and $m+1$ vertices; its $i$-th edge is the base edge of $f_i$.
 
**Figure 2: the set $\mathfrak{S}_S$ (20 configurations)**
 
| $t(X)$ | vertices | edges | $P(X)$ edges | $P(X)$ vertices |
|:---|---:|---:|---:|---:|
| $(3)$ | 3 | 3 | 1 | 2 |
| $(3, 5)$ | 6 | 7 | 2 | 3 |
| $(5)$ | 5 | 5 | 1 | 2 |
| $(3, 5, 3)$ | 7 | 9 | 3 | 4 |
| $(6, 3, 6)$ | 10 | 12 | 3 | 4 |
| $(6, 3, 6, 5)$ | 13 | 16 | 4 | 5 |
| $(3, 6, 6, 3)$ | 12 | 15 | 4 | 5 |
| $(3, 5, 6, 3)$ | 11 | 14 | 4 | 5 |
| $(6, 3, 6, 6, 3)$ | 15 | 19 | 5 | 6 |
| $(6, 3, 6, 5, 3)$ | 14 | 18 | 5 | 6 |
| $(3, 6)$ | 7 | 8 | 2 | 3 |
| $(3, 6, 5)$ | 10 | 12 | 3 | 4 |
| $(9, 3, 5, 3)$ | 13 | 16 | 4 | 5 |
| $(3, 9, 3, 5, 3)$ | 14 | 18 | 5 | 6 |
| $(3, 9, 3, 5)$ | 13 | 16 | 4 | 5 |
| $(5, 3, 9, 3, 5)$ | 15 | 19 | 5 | 6 |
| $(3, 6, 6, 3, 6, 6, 3)$ | 20 | 26 | 7 | 8 |
| $(3, 6, 5, 6, 3)$ | 15 | 19 | 5 | 6 |
| $(9, 3, 6)$ | 13 | 15 | 3 | 4 |
| $(3, 9, 3, 6)$ | 14 | 17 | 4 | 5 |
 
**Figure 3: the set $\mathfrak{S}_C$ (16 composite configurations)**
 
In the composite configurations the bold path $P(X)$ is the horizontal base path along the bottom outer boundary. Only faces of the lowest layer contribute an edge to $P(X)$; a superscripted face (such as the $3$ in $5^3$) or a face of an upper row lies strictly above $P(X)$ and contributes no edge.
 
| set | $t(X)$ | vertices | edges | $P(X)$ edges | $P(X)$ vertices |
|:---|:---|---:|---:|---:|---:|
| $\mathfrak{S}_C^{3}$ | $(3, 5^3)$ | 7 | 9 | 2 | 3 |
| $\mathfrak{S}_C^{5}$ | $(6^{656}6)$ | 20 | 25 | 2 | 3 |
| $\mathfrak{S}_C^{5}$ | $(6^6 5^6 6)$ | 18 | 22 | 3 | 4 |
| $\mathfrak{S}_C^{6}$ | $(6^{\underline{3}}6)$ | 12 | 15 | 2 | 3 |
| $\mathfrak{S}_C^{6}$ | $(6^{\underline{3}}6, 5)$ | 15 | 19 | 3 | 4 |
| $\mathfrak{S}_C^{6}$ | $(6^{\underline{3}}6, 5, 3)$ | 16 | 21 | 4 | 5 |
| $\mathfrak{S}_C^{6}$ | $(6^{\underline{3}}6, 6, 3)$ | 17 | 22 | 4 | 5 |
| $\mathfrak{S}_C^{6^\ast}$ | $(6^{\underline{9}}6)$ | 15 | 18 | 2 | 3 |
| $\mathfrak{S}_C^{9}$ | $(9, 3, 5^3)$ | 12 | 15 | 3 | 4 |
| $\mathfrak{S}_C^{9}$ | $(3, 9, 3, 5^3)$ | 13 | 17 | 4 | 5 |
| $\mathfrak{S}_C^{9}$ | $(5, 9, 3, 5^3)$ | 15 | 19 | 4 | 5 |
| $\mathfrak{S}_C^{9}$ | $(5, 3, 9, 3, 5^3)$ | 15 | 20 | 5 | 6 |
| $\mathfrak{S}_C^{9}$ | $(5^3, 3, 9, 3, 5^3)$ | 15 | 21 | 5 | 6 |
| $\mathfrak{S}_C^{9}$ | $(9, 5^3, 3)$ | 13 | 16 | 3 | 4 |
| $\mathfrak{S}_C^{9}$ | $(3, 9, 5^3, 3)$ | 14 | 18 | 4 | 5 |
| $\mathfrak{S}_C^{9}$ | $(5^3, 3, 9, 5, 9, 3, 5^3)$ | 25 | 33 | 7 | 8 |
 
The notation of the composite configurations is explained in the note above and, with the exact face structure, in §8.
 
Let $H \subseteq G$ (together with its induced embedding in $G$) and let $f \in F(G)$. We say that $H$ is a cluster of $f$ of type $X$, if the following holds:
1. $H \cong X$, for some $X \in \mathfrak{S}_{\text{all}}$.
2. $H$ is a union of faces of $G$, each distinct from $f$.
3. $P(H) \subseteq f$.

Let $H \subseteq G$, $f \in F(G)$ and suppose that $H$ satisfies (1)–(3) with respect to $f$. The type of $H$ is denoted by $t(H)$ (then $t(H) \in \mathfrak{S}_{\text{all}}$). We denote by $F(H)$ the set of all faces of $H$ excluding the unique face of $H$ which contains $P(H)$ entirely. We denote by $\operatorname{Chain}(H)$, the set of faces of $H$ that have at least one edge in common with $P(H)$, excluding the unique face of $H$ which contains $P(H)$. The reader may verify by inspection of $\mathfrak{S}_{\text{all}}$ that $\operatorname{Chain}(H)$ is a chain of $f$.
 
For $f \in F(G)$, define $\Upsilon_f$ to be the set of all clusters of $f$. Note that distinct clusters in $\Upsilon_f$ may not be disjoint.
 
Next we eliminate redundancies in $\Upsilon_f$. This is done by constructing a set $\Pi_f \subseteq \Upsilon_f$ that captures the structure of $\Upsilon_f$ but in which the clusters are pairwise disjoint as much as possible. Let $Z \subseteq \Gamma_G(f)$ be such that $g \in Z$ if and only if there exists $c \in \Upsilon_f$ with $g \in F(c)$. Define $\Pi_f \subseteq \Upsilon_f$ so that the following conditions hold:
- For every $g \in Z$, there exists $c \in \Pi_f$ with $g \in F(c)$.
- If $c \in \Pi_f$, then $F(c) \not\subseteq F(c')$ for every $c' \in \Upsilon_f$ distinct from $c$.
Clearly, $\Pi_f$ is well-defined.
 
**Hypothesis A.** Let $f$ be a $k$-face, $k \ge 9$. Let $x_1, \dots, x_k \in V(f)$ be the vertices of $f$ in a cyclic order. Let $\Upsilon_f$ and $\Pi_f$ be as defined above.
 
**Lemma 3.4.** Under Hypothesis A, let $c_1, c_2 \in \Pi_f$ be distinct. Then,
1. $P(c_1)$ and $P(c_2)$ are disjoint.
2. If $t(c_1), t(c_2) \in \mathfrak{S}_F$ and $k \in \{9, 10, 17, 18\}$, then $c_1$ and $c_2$ are disjoint unless $t(c_i) = (5, 9, 3, 5^3)$, for some $1 \le i \le 2$, and then $c_{3-i}$ is disjoint from $c_i'$, where $c_i' \subseteq c_i$ is a sub-cluster of $c_i$ of type $(9, 3, 5^3)$.
3. If $t(c_1), t(c_2) \in \mathfrak{S}_P$, then $c_1$ and $c_2$ are disjoint, unless $t(c_1) = t(c_2) = (6, 3, 6)$ or $t(c_i) = (5, 9, 3, 5^3)$, for some $1 \le i \le 2$. In the latter cases $c_{3-i}$ is disjoint from $c_i'$, where $c_i' \subseteq c_i$ is the sub-cluster of $c_i$ of type $(9, 3, 5^3)$.
4. If $t(c_1) \in \{(6^{\underline{3}}6), (6^{\underline{3}}6, 5), (6^{\underline{9}}6)\}$, then $\operatorname{Chain}(c_1)$ and $c_2$ are disjoint.
5. Suppose $c_1, c_2, \dots, c_m \in \Pi_f$ and $t(c_i) = (6, 3, 6)$ ($i = 1, \dots, m$). Then each $c_i$ ($i = 1, \dots, m$) contains a sub-cluster $\hat{c}_i$ of type $(3, 6)$ such that for distinct $1 \le j, r \le m$, $\hat{c}_j$ and $\hat{c}_r$ are disjoint.

**Proof of Lemma 3.4(1) for $t(c_1), t(c_2) \in \mathfrak{S}_S \setminus \mathfrak{S}^9$.** *(Pairs involving $\mathfrak{S}_C \cup \mathfrak{S}^9$ are covered by Lemmas 3.8–3.13.)*

Let $\mathfrak{S}_0 := \mathfrak{S}_S \setminus \mathfrak{S}^9$, consisting of the 14 pure-chain types:
$$(3),\ (5),\ (3,5),\ (3,5,3),\ (3,6),\ (3,6,5),\ (6,3,6),\ (6,3,6,5),\ (3,6,6,3),$$
$$(3,5,6,3),\ (6,3,6,6,3),\ (6,3,6,5,3),\ (3,6,6,3,6,6,3),\ (3,6,5,6,3).$$

Assume for a contradiction that $c_1, c_2 \in \Pi_f$ are distinct with $t(c_1), t(c_2) \in \mathfrak{S}_0$ and $V(P(c_1)) \cap V(P(c_2)) \ne \emptyset$. Since $F(c_1) \not\subseteq F(c_2)$ and $F(c_2) \not\subseteq F(c_1)$, $F(c_1) \cup F(c_2)$ contains a contiguous sequence of faces on $\partial f$ whose type word is $W = A \cdot M \cdot B$ with $A, B \ne \emptyset$ (and $M = F(c_1) \cap F(c_2)$ possibly empty when $P(c_1), P(c_2)$ share only an endpoint), where $A \cdot M = t(c_1)$ and $M \cdot B = t(c_2)$ (up to reversal of cluster types).

Every forbidden consecutive pattern below has length $\le 6 < 9 \le |f|$ (so it appears as a proper subpath of $\partial f$):
* **Forbidden by Corollary 2.3(1–4):** $(3,3)$, $(5,5)$, $(3,6,3)$, $(5,3,5)$ (apex of $3$ makes the two $5$-faces adjacent), and $(5,3,6), (6,3,5)$ (apex of $3$ is a $(3,5,6)$-vertex).
* **Forbidden by Corollary 3.3 (and reversals) restricted to length $\le 6$:** $(5,6,3,6,6)$, $(5,6,3,6,5)$, $(6,3,6,5,6)$, and $(6,3,6,6,3,6)$.

Every merged word $W \in \mathfrak{S}_0$ arising below has length $\le 7 < 9 \le |f|$ and forms a valid chain of $f$ by Lemmas 3.1 and 3.2 (in particular, $(3,6,5,6,3)$ by Lemma 3.2(2) on $(6,5,6)$ and Lemma 3.1 twice; $(3,6,6,3,6,6,3)$ by Lemma 3.2(4) on $(6,6,3,6,6)$ and Lemma 3.1 twice), contradicting the maximality of $c_1, c_2 \in \Pi_f$.

1. **$M = \emptyset$ (consecutive on $f$, junction faces $a \in \operatorname{end}(A)$ and $b \in \operatorname{start}(B)$):**
   * $(a,b) \in \{(3,3), (5,5)\}$: forbidden by 2.3(1, 2).
   * $(a,b) = (3,6)$ (or $(6,3)$): every type in $\mathfrak{S}_0$ starting with $6$ (up to reversal) starts with $(6,3)$, giving $(3,6,3)$, forbidden by 2.3(3).
   * $(a,b) = (3,5)$ (or $(5,3)$): $A$ cannot end in $(5,3)$ or $(6,3)$ (gives $(5,3,5)$ or $(6,3,5)$), so $c_1 = (3)$. For all four types in $\mathfrak{S}_0$ starting with $5$ (up to reversal) — $(5), (5,3), (5,6,3), (5,6,3,6)$ — prepending $3$ yields a type in $\mathfrak{S}_0$, contradicting $\Pi_f$-maximality.
   * $(a,b) = (5,6)$ (or $(6,5)$): $c_1 \in \{(5), (3,5), (3,6,5), (6,3,6,5)\}$ and $c_2$ starts with $(6,3)$ (up to reversal). Merging gives either $(5,6,3), (3,5,6,3), (3,6,5,6,3), (5,6,3,6), (3,5,6,3,6) \in \mathfrak{S}_0$ (up to reversal; maximality), or a contiguous subword in $\{(6,3,6,5,6), (5,6,3,6,5), (5,6,3,6,6)\}$ (Corollary 3.3).
   * $(a,b) = (6,6)$: $c_1$ ends in $(3,6)$ and $c_2$ starts with $(6,3)$ (up to reversal). If either contains $(5,6,3,6)$, $W$ contains $(5,6,3,6,6)$ (3.3). Otherwise $c_1 \in \{(3,6), (6,3,6), (3,6,6,3,6)\}$ and $c_2 \in \{(6,3), (6,3,6), (6,3,6,6,3)\}$ (up to reversal), whose concatenation is either in $\{(3,6,6,3), (6,3,6,6,3), (3,6,6,3,6,6,3)\} \subseteq \mathfrak{S}_0$ (maximality) or contains $(6,3,6,6,3,6)$ (3.3).

2. **$M \ne \emptyset$ (overlapping on $\ge 1$ face):**
   * $M = (6)$: impossible, since no type in $\mathfrak{S}_0$ (up to reversal) begins with $(6,5)$ or $(6,6)$, and $(3,6,3)$ violates 2.3(3).
   * $M = (5)$: $A$ ends in $a \in \{3,6\}$ and $B$ starts with $b \in \{3,6\}$. Each pair (up to reversal) from $c_1 \in \{(3,5), (3,6,5), (6,3,6,5)\}$ and $c_2 \in \{(5,3), (5,6,3), (5,6,3,6)\}$ either merges into $\{(3,5,3), (3,5,6,3), (3,5,6,3,6), (3,6,5,6,3)\} \subseteq \mathfrak{S}_0$ (up to reversal; maximality) or contains $(6,3,6,5,6)$ (3.3).
   * $M = (3)$: $a = b = 6$ (else $(5,3,5)$, $(5,3,6)$, or $(6,3,5)$), so $W$ has $(6,3,6)$ centered at $M$. Checking $c_1$ ending in $(6,3)$ against $c_2$ starting with $(3,6)$ (up to reversal) either yields a type in $\mathfrak{S}_0$ (maximality) or contains a pattern from 3.3.
   * $|M| \ge 2$: by inspection of $\mathfrak{S}_0$, the only proper suffix/prefix overlaps of length $\ge 2$ (up to reversal) are $M \in \{(3,6), (6,3,6), (3,6,5), (3,6,6,3)\}$. Every pair $(c_1, c_2)$ overlapping on these $M$ either merges into $\{(6,3,6,5), (6,3,6,5,3), (6,3,6,6,3), (3,6,6,3,6,6,3)\} \subseteq \mathfrak{S}_0$ (maximality) or contains a forbidden pattern from 3.3.

In all cases we reach a contradiction; hence $P(c_1) \cap P(c_2) = \emptyset$. $\square$

---

**Proof of Lemma 3.4(2).** Let $c_1, c_2 \in \Pi_f$ be distinct with $t(c_1), t(c_2) \in \mathfrak{S}_F$ and $k \in \{9, 10, 17, 18\}$. By 3.4(1), $P(c_1)$ and $P(c_2)$ are disjoint.

Partition $\mathfrak{S}_F$ into four disjoint subsets:
$$\mathfrak{S}_F = \mathfrak{S}_C^3 \;\cup\; \mathfrak{S}^9 \;\cup\; (\mathfrak{S}_C^6 \cap \mathfrak{S}_F) \;\cup\; \mathfrak{S}_{F,0},$$
where $\mathfrak{S}_{F,0} := \mathfrak{S}_F \cap (\mathfrak{S}_S \setminus \mathfrak{S}^9)$ consists of the 13 pure-chain types:
$$(3),\ (3,5),\ (3,5,3),\ (3,6),\ (3,6,5),\ (6,3,6),\ (6,3,6,5),$$
$$(3,6,6,3),\ (3,5,6,3),\ (6,3,6,6,3),\ (6,3,6,5,3),\ (3,6,6,3,6,6,3),\ (3,6,5,6,3).$$

* If either $t(c_1)$ or $t(c_2)$ lies in $\mathfrak{S}_C^3$, then $c_1$ and $c_2$ are disjoint by 3.10.
* If either lies in $\mathfrak{S}^9$ (which includes $\mathfrak{S}_C^9$), the claim follows from 3.11 (since $(5) \notin \mathfrak{S}_F$, the only exception is $t(c_i) = (5, 9, 3, 5^3)$, in which case $c_{3-i}$ is disjoint from the $(9, 3, 5^3)$ sub-cluster $c_i' \subseteq c_i$).
* If either lies in $\mathfrak{S}_C^6 \cap \mathfrak{S}_F = \{(6^{\underline{3}}6, 5, 3), (6^{\underline{3}}6, 6, 3)\}$, then $c_1$ and $c_2$ are disjoint by 3.13(ii).

It remains to assume $t(c_1), t(c_2) \in \mathfrak{S}_{F,0}$. By inspection, every face of every cluster in $\mathfrak{S}_{F,0}$ belongs to at least one sub-chain of type in $\mathcal{B} := \{(3), (3,5), (3,6), (3,6,5)\}$ (up to reversal):
* $(3,5,3) = (3,5) \cup (5,3)$; $(6,3,6) = (6,3) \cup (3,6)$; $(6,3,6,5) = (6,3) \cup (3,6,5)$;
* $(3,6,6,3) = (3,6) \cup (6,3)$; $(3,5,6,3) = (3,5) \cup (6,3)$; $(6,3,6,6,3) = (6,3) \cup (3,6) \cup (6,3)$;
* $(6,3,6,5,3) = (6,3) \cup (3,6,5) \cup (5,3)$; $(3,6,6,3,6,6,3) = (3,6) \cup (6,3) \cup (3,6) \cup (6,3)$;
* $(3,6,5,6,3) = (3,6,5) \cup (5,6,3)$.

Thus it suffices to prove that any two chains $d_1 \subseteq c_1$ and $d_2 \subseteq c_2$ with $t(d_1), t(d_2) \in \mathcal{B}$ are disjoint. Since $P(d_1) \subseteq P(c_1)$ and $P(d_2) \subseteq P(c_2)$, we have $P(d_1) \cap P(d_2) = \emptyset$. Note that the proofs of 3.5(1) and 3.5(2) use only $P(d_1) \cap P(d_2) = \emptyset$, $k \in \{9, 10, 17, 18\}$, 1.3, 2.1, 2.3(0,3), and 3-connectivity (never $\Pi_f$-maximality), so they apply to all such sub-chains $d_1, d_2$.

1. **No 3-face of $d_1$ intersects $d_2$ (and symmetrically):** Let $t \in F(d_1)$ with $|t| = 3$. Since $P(d_1) \cap P(d_2) = \emptyset$, $t \notin F(d_2)$. By 2.3(1), $t$ is disjoint from the 3-face $f_1 \in F(d_2)$. By 2.3(3), $t$ is disjoint from any 6-face $f_2 \in F(d_2)$ (as $f_2$ is already adjacent to $f_1 \ne t$). If $t$ intersected a 5-face $p \in F(d_2)$, then $t$ would be a 3-face adjacent to both $f$ and $p$, so its two edges $E(t) \cap E(f)$ and $E(t) \cap E(p)$ would meet at a vertex in $V(P(d_1)) \cap V(P(d_2))$, contradicting $P(d_1) \cap P(d_2) = \emptyset$. In particular, this settles all pairs involving $(3)$.
2. **$(3,5)$ vs. $(3,5)$:** The 3-faces are disjoint from the opposite chain by (1), and the two 5-faces are disjoint by 2.3(2).
3. **$(3,6)$ vs. $\{(3,5), (3,6), (3,6,5)\}$:** Disjoint by 3.5(1) and 3.5(2) (as $k \in \{9, 10, 17, 18\}$).
4. **$(3,5)$ vs. $(3,6,5)$:** Write $F(d_2) = \{f_1(3), f_2(6), f_3(5)\}$. Then $d_1 \cap \{f_1, f_2\} = \emptyset$ by 3.5(1), and $d_1 \cap f_3 = \emptyset$ by (1) and 2.3(2).
5. **$(3,6,5)$ vs. $(3,6,5)$:** Write $F(d_1) = \{g_1(3), g_2(6), g_3(5)\}$ and $F(d_2) = \{f_1(3), f_2(6), f_3(5)\}$. Then $\{g_1, g_2\} \cap d_2 = \emptyset$ and $d_1 \cap \{f_1, f_2\} = \emptyset$ by 3.5(2), while $g_3 \cap f_3 = \emptyset$ by 2.3(2).

Hence $d_1 \cap d_2 = \emptyset$ for all sub-chains $d_1 \subseteq c_1, d_2 \subseteq c_2$, so $c_1$ and $c_2$ are disjoint. $\square$

---

**Proof of Lemma 3.4(3).** Let $c_1, c_2 \in \Pi_f$ be distinct with $t(c_1), t(c_2) \in \mathfrak{S}_P$ and $k \ge 9$. By 3.4(1), $P(c_1)$ and $P(c_2)$ are disjoint.

Partition $\mathfrak{S}_P$ into four disjoint subsets:
$$\mathfrak{S}_P = \mathfrak{S}_C^3 \;\cup\; \mathfrak{S}^9 \;\cup\; (\mathfrak{S}_C^6 \cap \mathfrak{S}_P) \;\cup\; \mathfrak{S}_{P,0},$$
where $\mathfrak{S}_{P,0} := \mathfrak{S}_P \cap (\mathfrak{S}_S \setminus \mathfrak{S}^9)$ consists of the 11 pure-chain types: $\{(3), (3,5), (3,5,3)\}$ together with the 8 types containing $6$-faces,
$$\mathcal{H} := \{(6,3,6),\ (6,3,6,5),\ (6,3,6,5,3),\ (3,5,6,3),\ (3,6,5,6,3),\ (3,6,6,3),\ (6,3,6,6,3),\ (3,6,6,3,6,6,3)\}.$$

* If either $t(c_1)$ or $t(c_2)$ lies in $\mathfrak{S}_C^3$, then $c_1$ and $c_2$ are disjoint by 3.10.
* If either lies in $\mathfrak{S}^9$ (which includes $\mathfrak{S}_C^9$), the claim follows from 3.11 (as $(5) \notin \mathfrak{S}_P$, the only exception is $t(c_i) = (5,9,3,5^3)$, in which case $c_{3-i}$ is disjoint from the $(9,3,5^3)$ sub-cluster $c_i' \subseteq c_i$).
* If either lies in $\mathfrak{S}_C^6 \cap \mathfrak{S}_P = \{(6^{\underline{3}}6, 5, 3), (6^{\underline{3}}6, 6, 3)\}$, then $c_1$ and $c_2$ are disjoint by 3.13(ii).

It remains to assume $t(c_1), t(c_2) \in \mathfrak{S}_{P,0}$ and not $t(c_1) = t(c_2) = (6,3,6)$. Note that 3.5(1) (for $(3,6)$ vs. $(3,5)$) and 3.6(1)–(4) hold for all $k \ge 9$ and rely only on $P(d_1) \cap P(d_2) = \emptyset$, 1.3, 2.1, 2.2(1), 2.3(0–3), and 3-connectivity (not on $\Pi_f$-maximality), so they apply to sub-chains $d_1 \subseteq c_1, d_2 \subseteq c_2$.

1. **Basic exclusions:**
   * *Every $3$-face of $c_1$ is disjoint from $c_2$ (and symmetrically):* 2.3(1) rules out $3$-faces; 2.3(3) rules out $6$-faces (every $6$-face in $\mathfrak{S}_{P,0}$ is adjacent to a $3$-face in its own cluster); and cubicity with $P(c_1) \cap P(c_2) = \emptyset$ rules out $5$-faces.
   * *Every $5$-face of $c_1$ is disjoint from every $5$-face of $c_2$:* Immediate from 2.3(2).
   * *Every $(3,5)$ sub-chain of $c_1$ is disjoint from $c_2$ (and symmetrically):* Every $6$-face of $c_2$ lies in a $(3,6)$ sub-chain, which is disjoint from $(3,5)$ by 3.5(1); $3$- and $5$-faces of $c_2$ are excluded above.

   This settles all pairs involving $(3)$, $(3,5)$, or $(3,5,3)$. Hence assume $t(c_1), t(c_2) \in \mathcal{H}$, not both $(6,3,6)$.

2. **Either $t(c_1)$ or $t(c_2)$ lies in $\{(6,3,6,5), (6,3,6,5,3)\}$:** By symmetry assume $c_1$ has this type. Then $c_1$ is covered by a $(6,3,6,5)$ sub-chain $d_1$ (plus at most one $3$-face, disjoint from $c_2$ by (1)). Every face of $c_2 \in \mathcal{H}$ lies in a sub-chain of type in $\{(3), (3,5), (3,6), (3,6,5)\}$ (up to reversal): $(3)$ and $(3,5)$ sub-chains are disjoint from $d_1$ by (1), while $(3,6)$ and $(3,6,5)$ sub-chains are disjoint from $d_1$ by 3.6(1). Thus $c_1$ and $c_2$ are disjoint.

3. **Either $t(c_1)$ or $t(c_2)$ lies in $\{(3,5,6,3), (3,6,5,6,3)\}$:** By symmetry assume $c_1$ has this type, and $t(c_2) \in \mathcal{H} \setminus \{(6,3,6,5), (6,3,6,5,3)\}$. Every $3$-face of $c_2$ is disjoint from $c_1$ by (1), and every $6$-face of $c_2$ lies in a $(3,6)$ sub-chain, hence is disjoint from $c_1$ by 3.6(3). If $c_2$ contains a $5$-face $p$, then either:
   * $t(c_2) = (3,5,6,3)$, so $p$ lies in a $(3,5)$ sub-chain and is disjoint from $c_1$ by (1); or
   * $t(c_2) = (3,6,5,6,3)$, so $p$ cannot meet a $3$- or $5$-face of $c_1$ by (1), nor a $6$-face of $c_1$ (every $6$-face of $c_1$ lies in a $(3,6)$ sub-chain, which is disjoint from $c_2$ by 3.6(3)).

   Thus $c_1$ and $c_2$ are disjoint.

4. **Remaining pairs from $\{(6,3,6), (3,6,6,3), (6,3,6,6,3), (3,6,6,3,6,6,3)\}$, not both $(6,3,6)$:** Decompose $(3,6,6,3,6,6,3)$ as the union of two $(3,6,6,3)$ sub-chains and $(6,3,6,6,3)$ as $(6,3,6) \cup (3,6,6,3)$. Every remaining pair $\{c_1, c_2\}$ then reduces to pairs of sub-chains of types:
   * $(3,6,6,3)$ vs. $(6,3,6)$ or $(3,6,6,3)$ — disjoint by 3.6(2);
   * $(6,3,6,6,3)$ vs. $(6,3,6)$ or $(3,6,6,3)$ — disjoint by 3.6(4).

Hence $c_1$ and $c_2$ are disjoint in all cases. $\square$

---

**Proof of Lemma 3.4(4).** Let $c_1, c_2 \in \Pi_f$ be distinct with $t(c_1) \in \{(6^{\underline{3}}6), (6^{\underline{3}}6, 5), (6^{\underline{9}}6)\}$.

1. **$t(c_1) = (6^{\underline{3}}6)$:** Immediate from Lemma 3.13(i), which gives that $\operatorname{Chain}(c_1)$ and $c_2$ are disjoint.
2. **$t(c_1) = (6^{\underline{3}}6, 5)$:** Since $(6^{\underline{3}}6, 5) \in \mathfrak{S}_C^6 \setminus \{(6^{\underline{3}}6)\}$, Lemma 3.13(ii) gives that $c_1$ and $c_2$ are disjoint; hence $\operatorname{Chain}(c_1) \subseteq c_1$ is disjoint from $c_2$.
3. **$t(c_1) = (6^{\underline{9}}6)$:** Write $F(c_1) = \{f_1, f_2, f_3, f_4\}$ with $\operatorname{Chain}(c_1) = \{f_1, f_2\}$ ($|f_1| = |f_2| = 6$), $|f_3| = 3$, and $|f_4| = 9$. By Lemma 3.9, $c_1$ and $c_2$ are disjoint — and hence $\operatorname{Chain}(c_1) \cap c_2 = \emptyset$ — unless $t(c_2) = (3)$. If $t(c_2) = (3)$, let $F(c_2) = \{g\}$. Since $F(c_2) \not\subseteq F(c_1)$, we have $g \ne f_3$. Because both $6$-faces $f_1, f_2$ are already adjacent to the $3$-face $f_3$, Corollary 2.3(3) implies $g$ is adjacent to neither $f_1$ nor $f_2$; by Lemma 1.3, $g$ is disjoint from both, so $\operatorname{Chain}(c_1)$ and $c_2$ are disjoint. $\square$

---

**Proof of Lemma 3.4(5).** Let $c_1, \dots, c_m \in \Pi_f$ have $t(c_i) = (6,3,6)$. For each $i$, write $F(c_i) = \{L_i, t_i, R_i\}$ in clockwise order along $\partial f$ ($|L_i| = |R_i| = 6$, $|t_i| = 3$), with outer $9$-cycle
$$\partial c_i = x_1^i x_2^i x_3^i x_4^i z_1^i z_2^i u_i w_2^i w_1^i x_1^i,$$
where $P(c_i) = x_1^i x_2^i x_3^i x_4^i$, $y_i$ is the apex of $t_i$, and $L_i \cap R_i = \{y_i u_i\}$.

By 3.4(1), $P(c_i) \cap P(c_j) = \emptyset$ for $i \ne j$. Since $t_i$'s only neighbors are $f, L_i, R_i$, we have $t_i \cap c_j = \emptyset$; and since $V(c_j) \cap V(f) = V(P(c_j))$ by Lemma 1.3, $x_1^i, x_4^i \notin V(c_j)$. By Lemma 1.3, any shared vertex between $c_i$ and $c_j$ forces a shared edge, so $c_i \cap c_j \ne \emptyset \iff |E(c_i) \cap E(c_j)| \ge 1$, and $E(c_i) \cap E(c_j)$ is a subset of the 4 shareable edges $\{w_1^i w_2^i, w_2^i u_i, u_i z_2^i, z_2^i z_1^i\}$ of $c_i$ (and similarly for $c_j$).

We establish three claims for any distinct $i, j \in \{1, \dots, m\}$:

1. **No single-edge contact:** If $|E(c_i) \cap E(c_j)| = 1$, then by Lemma 1.3, $V(c_i) \cap V(c_j)$ consists solely of the two endpoints of that edge, so $\partial c_i \triangle \partial c_j$ is a simple $16$-cycle ($9 + 9 - 2 = 16$), contradicting Corollary 2.3(0). Hence $c_i \cap c_j \ne \emptyset \implies |E(c_i) \cap E(c_j)| \ge 2$.
2. **Planarity exclusion:** In the dual $G^*$, the edges from $f^*$ to $L_i^*, R_i^*, L_j^*, R_j^*$ appear in that cyclic order around $f^*$. If $L_i^* L_j^* \in E(G^*)$, the cycle $f^* L_i^* L_j^* f^*$ separates $R_i^*$ from $R_j^*$, so $R_i^* R_j^* \notin E(G^*)$. Thus $L_i \cap L_j = \emptyset$ or $R_i \cap R_j = \emptyset$.
3. **Exact structure of an intersecting pair:** Suppose $c_i \cap c_j \ne \emptyset$.
   * *At least one of $u_i \in V(c_j)$ or $u_j \in V(c_i)$ holds:* Otherwise $E(c_i) \cap E(c_j) \subseteq \{w_1^i w_2^i, z_2^i z_1^i\}$ and $\subseteq \{w_1^j w_2^j, z_2^j z_1^j\}$. By (1), both edges on each side are shared; by (2), $L_i$ shares $w_1^i w_2^i$ with $R_j$ ($z_2^j z_1^j$) and $R_i$ shares $z_2^i z_1^i$ with $L_j$ ($w_1^j w_2^j$). Since $\partial c_i$ and $\partial c_j$ traverse shared edges in opposite directions, $w_2^i = z_2^j$ and $z_2^i = w_2^j$, forming the $4$-cycle $w_2^i u_i z_2^i u_j w_2^i$, contradicting Corollary 2.3(0).
   * *Without loss of generality, $u_i \in V(c_j)$:* Since $\deg_G(u_i) = 3$, the third face incident to $u_i$ is a face $h \in \{L_j, R_j\}$, which by cubicity shares both $w_2^i u_i$ (with $L_i$) and $u_i z_2^i$ (with $R_i$). Opposite boundary orientation gives two symmetric cases:
     * If $h = R_j$, then $(w_2^i, u_i, z_2^i) = (z_1^j, z_2^j, u_j)$. Since $u_j = z_2^i$ is cubic and incident to $R_i, R_j, L_j$, $L_j$ must share $z_2^i z_1^i$ with $R_i$. Hence $E(c_i) \cap E(c_j) = \{w_2^i u_i, u_i z_2^i, z_2^i z_1^i\}$ (3 edges), and $L_i \cap L_j = \emptyset$ (as $w_2^i = z_1^j \notin V(L_j)$ by Lemma 1.3, so $w_1^i w_2^i$ cannot meet $L_j$).
     * If $h = L_j$, then $(w_2^i, u_i, z_2^i) = (u_j, w_2^j, w_1^j)$, forcing $R_j$ to share $w_1^i w_2^i$ with $L_i$. Symmetrically, $|E(c_i) \cap E(c_j)| = 3$ and $R_i \cap R_j = \emptyset$.

Because each intersecting pair $\{c_i, c_j\}$ uses 3 of the 4 shareable edges on both $c_i$ and $c_j$, only 1 shareable edge remains on each; by (1), no third cluster $c_r$ ($r \notin \{i, j\}$) can intersect $c_i$ or $c_j$. Thus the intersection graph of $\{c_1, \dots, c_m\}$ is a matching. For each matched pair $\{c_i, c_j\}$, set $(\hat{c}_i, \hat{c}_j) := (\{t_i, L_i\}, \{t_j, L_j\})$ in the $h = R_j$ case and $(\{t_i, R_i\}, \{t_j, R_j\})$ in the $h = L_j$ case; for each unmatched $c_i$, set $\hat{c}_i := \{t_i, L_i\}$. Then every $\hat{c}_i$ has type $(3,6)$ and $\hat{c}_j \cap \hat{c}_r = \emptyset$ for all $j \ne r$. $\square$

---

**Lemma 3.5.** Under Hypothesis A, let $c_1, c_2 \in \Pi_f$ be distinct and suppose $P(c_1)$ and $P(c_2)$ are disjoint. Then, $c_1$ and $c_2$ are disjoint provided that one of the following holds:
1. $t(c_1) = (3, 6)$ and $t(c_2) = (3, 5)$, or $k \in \{9, 10, 17, 18\}$ and $t(c_1) = t(c_2) = (3, 6)$.
2. $k \in \{9, 10, 17, 18\}$, $t(c_1) = (3, 6)$, and $t(c_2) = (3, 6, 5)$.

*Proof.* Let $F(c_1) = \{g_1, g_2\}$ such that $|g_1| = 3$ and $|g_2| = 6$. Assume, without loss of generality, that $V(g_1) \cap V(f) = \{x_1, x_2\}$ and $V(g_2) \cap V(f) = \{x_2, x_3\}$. Let $\{u_1, \dots, u_4\} \subseteq V(g_2)$ such that $u_1 x_2, u_4 x_3 \in E(g_2)$ and $u_i u_{i+1} \in E(g_2)$, for $1 \le i \le 3$. Note that $V(g_1) = \{x_1, u_1, x_2\}$.
 
**(1)** Assume for a contradiction that the claim is false. Let $F(c_2) = \{f_1, f_2\}$ such that $|f_1| = 3$ and $|f_2| \in \{5, 6\}$. Since $P(c_1)$ and $P(c_2)$ are disjoint, $E(f) \cap (E(f_1) \cup E(f_2)) = \{x_j x_{j+1}, x_{j+1} x_{j+2}\}$, for some $4 \le j \le k - 1$.
 
Two cases are possible. Either $E(f) \cap E(f_1) = \{x_j x_{j+1}\}$ or $E(f) \cap E(f_1) = \{x_{j+1} x_{j+2}\}$. We prove the former case. The latter case is resolved using the exact same argument.
 
Let $v \in V(f_1)$, other than $x_j$ and $x_{j+1}$. Since $P(c_1)$ and $P(c_2)$ are disjoint, $f_1 \cap (g_1 \cup g_2) = \emptyset$. Hence $V(c_1) \cap V(c_2) \subseteq V(f_2)$, and together with 1.3, it follows that $|E(c_1) \cap E(c_2)| = 1$. Since $P(c_1)$ and $P(c_2)$ are disjoint and $g_1$ is a 3-face, $f_2$ is adjacent to $g_2$ on the edge $u_2 u_3$ or $u_3 u_4$.
 
We show that $|f_2| \ne 5$. For suppose $|f_2| = 5$. If $f_2$ and $g_2$ are adjacent on $u_2 u_3$, then by 2.1, $v u_3, x_{j+2} u_2 \in E(G)$. Let $C := x_{j+2} x_{j+3} \dots x_k x_1 u_1 u_2 x_{j+2}$. If $x_{j+2} = x_k$, then $C$ is a 4-cycle, otherwise $\{x_{j+2}, x_1\}$ is a 2-cut; a contradiction. If $f_2$ and $g_2$ are adjacent on $u_3 u_4$, then by 2.1, $v u_4, x_{j+2} u_4 \in E(G)$. Let $C := u_4 x_3 x_4 \dots x_j v u_4$. If $j = 4$, then $C$ is a 4-cycle, otherwise, $\{x_3, x_j\}$ is a 2-cut; all cases lead to a contradiction, and hence $|f_2| \ne 5$.
 
Suppose then that $|f_2| = 6$ and $k \in \{9, 10, 17, 18\}$. Let $S = f \cup g_1 \cup g_2 \cup f_1$. Let $Q_1$ and $Q_2$ be two paths such that $V(Q_1), V(Q_2) \subseteq V(f)$, $Q_1 = x_{j+3} \dots x_k$, and $Q_2 = x_4 \dots x_{j-1}$ (possibly $Q_1$ or $Q_2$ are empty).
 
*Case 1.* Suppose that $E(f_2) \cap E(g_2) = \{u_2 u_3\}$. First we see that $x_{j+2} u_2 \notin E(G)$. Indeed, if $x_{j+2} u_2 \in E(G)$, let $C := x_{j+2} x_{j+3} \dots x_k x_1 u_1 u_2 x_{j+2}$. If $Q_1$ is empty, then $x_{j+2} = x_k$, and $C$ is a 4-cycle. If $|Q_1| \ge 1$, then $\{x_{j+2}, x_1\}$ is a 2-cut. Hence, $x_{j+2} u_2 \notin E(G)$. By 1.3 and as $|f_2| = 6$, it follows that $u_3 v \in E(G)$ and there is $z \in V(f_2)$, such that $z \notin V(S)$ and $z u_2, z x_{j+2} \in E(G)$. As $k \in \{9, 10, 17, 18\}$, then $|Q_1| + |Q_2| \in \{3, 4, 11, 12\}$. By 2.3(0), it is easily seen that $|Q_1| \in \{1, 4, 5, 12\}$. Hence, as $|Q_1| + |Q_2| \in \{3, 4, 11, 12\}$, $|Q_2| \in \{0, 1, 2, 3, 6, 7, 8, 10, 11\}$. But then it can be easily verified that for each possible value of $|Q_2|$, $G$ contains an 8- or 16-cycle; a contradiction.
 
*Case 2.* Assume that $E(f_2) \cap E(g_2) = \{u_3 u_4\}$. As in Case (1), we first show that $v u_4 \notin E(G)$. Indeed, if $v u_4 \in E(G)$, then let $C = u_4 x_3 x_4 \dots x_j v$. If $Q_1$ is empty, then $x_j = x_4$ and $C$ is a 4-cycle. If $|Q_1| \ge 1$ then $\{x_3, x_{j+1}\}$ is a 2-cut. Hence, $v u_4 \notin E(G)$. By 1.3 and as $|f_2| = 6$, it follows that $u_3 x_{j+2} \in E(G)$ and there is $z \in V(f_2)$ such that $z \notin V(S)$, and $z u_4, z v \in E(G)$. As $k \in \{9, 10, 17, 18\}$, $|Q_1| + |Q_2| \in \{3, 4, 11, 12\}$. By 2.3(0), it is easily seen that $|Q_1| \in \{4, 12\}$. Hence, as $|Q_1| \in \{4, 12\}$, $|Q_2| \in \{0, 7, 8\}$, and again it is easy to find an 8- or a 16-cycle in $G$; a contradiction.
 
**(2)** Assume for a contradiction that $V(c_1) \cap V(c_2) \ne \emptyset$. Let $F(c_2) = \{f_1, f_2, f_3\}$ with $|f_1| = 3$, $|f_2| = 6$, and $|f_3| = 5$, and write $P(c_2) = x_j x_{j+1} x_{j+2} x_{j+3}$ for some $4 \le j \le k - 3$. Let $q_2 := j - 3 \ge 1$ and $q_1 := k - j - 2 \ge 1$ be the edge lengths of the paths $x_3 \dots x_j$ and $x_{j+3} \dots x_1$ along $f$; since $k \in \{9, 10, 17, 18\}$, we have $q_1 + q_2 = k - 5 \in \{4, 5, 12, 13\}$.

Because the proof of (1) for two $(3, 6)$-clusters uses only $P(c_1) \cap P(c_2) = \emptyset$, $k \in \{9, 10, 17, 18\}$, 1.3, 3-connectivity, and 2.3(0), it applies verbatim to $c_1$ and the sub-cluster $f_1 \cup f_2$, giving $c_1 \cap (f_1 \cup f_2) = \emptyset$. Hence $V(c_1) \cap V(c_2) = V(c_1) \cap V(f_3)$. Since $P(c_1) \cap P(c_2) = \emptyset$ and $g_1$ is a 3-face, $f_3 \cap g_1 = \emptyset$. By 1.3, $E(g_2) \cap E(f_3) = \{e\}$ for a unique edge $e \in \{u_2 u_3, u_3 u_4\}$.

Orient $\partial f$ clockwise so that each face in $c_1 \cup c_2$ is oriented counter-clockwise along $f$; then $\partial g_2 = x_2 x_3 u_4 u_3 u_2 u_1 x_2$, so $\partial f_3$ traverses $e$ as $u_2 \to u_3$ or $u_3 \to u_4$. Let $w$ be the unique vertex in $(V(f_2) \cap V(f_3)) \setminus V(f)$, let $v$ be the vertex in $V(f_1) \setminus V(f)$, and write the remaining two vertices of $f_2$ as $z_1, z_2$ (with $w z_1, z_1 z_2, z_2 v \in E(f_2)$). Because $|f_3| = 5$ and $V(e) \cap (V(f) \cup V(f_2)) = \emptyset$, $V(f_3)$ consists solely of its two vertices on $f$, $w$, and $V(e)$. Two orientations of $c_2$ are possible:

*Case A.* $E(f) \cap E(f_1) = \{x_j x_{j+1}\}$, $E(f) \cap E(f_2) = \{x_{j+1} x_{j+2}\}$, and $E(f) \cap E(f_3) = \{x_{j+2} x_{j+3}\}$. Then $\partial f_3 = x_{j+2} x_{j+3} a b w x_{j+2}$ where $(a, b) \in \{(u_2, u_3), (u_3, u_4)\}$.

* *Subcase A.1:* $e = u_2 u_3$, so $x_{j+3} u_2 \in E(G)$. If $q_1 = 1$, then $x_{j+3} x_1 u_1 u_2 x_{j+3}$ is a 4-cycle, contradicting 2.3(0). If $q_1 \ge 2$, then $u_1$ and $u_2$ have all three incident edges on or on the $f$-side of the cycle $x_{j+3} \dots x_1 u_1 u_2 x_{j+3}$, so $\{x_{j+3}, x_1\}$ is a 2-cut separating $x_{j+4}$ from $x_2$, contradicting 3-connectivity.
* *Subcase A.2:* $e = u_3 u_4$, so $x_{j+3} u_3, u_4 w \in E(G)$. Combining the $q_2$-edge path $x_3 \dots x_j$ along $f$ with the following $(x_j, x_3)$-paths yields simple cycles of lengths $q_2 + d$ for every $d \in \{5, \dots, 12\}$:
  * $d = 5$: $x_j x_{j+1} x_{j+2} w u_4 x_3$ (excludes $q_2 \in \{3, 11\}$),
  * $d = 6$: $x_j v x_{j+1} x_{j+2} w u_4 x_3$ (excludes $q_2 \in \{2, 10\}$),
  * $d = 7$: $x_j x_{j+1} v z_2 z_1 w u_4 x_3$ (excludes $q_2 \in \{1, 9\}$),
  * $d = 8$: $x_j x_{j+1} x_{j+2} x_{j+3} u_3 u_2 u_1 x_2 x_3$ (excludes $q_2 = 8$),
  * $d = 9$: $x_j x_{j+1} x_{j+2} w u_4 u_3 u_2 u_1 x_2 x_3$ (excludes $q_2 = 7$),
  * $d = 10$: $x_j v x_{j+1} x_{j+2} w u_4 u_3 u_2 u_1 x_2 x_3$ (excludes $q_2 = 6$),
  * $d = 11$: $x_j x_{j+1} v z_2 z_1 w u_4 u_3 u_2 u_1 x_2 x_3$ (excludes $q_2 = 5$),
  * $d = 12$: $x_j x_{j+1} v z_2 z_1 w x_{j+2} x_{j+3} u_3 u_2 u_1 x_2 x_3$ (excludes $q_2 = 4$).

  Since $q_2 \le 12$, this forces $q_2 = 12$ and hence $q_1 = 1$ ($x_{j+3} x_1 \in E(f)$). Then $x_1 x_{j+3} x_{j+2} w u_4 u_3 u_2 u_1 x_1$ is an 8-cycle, contradicting 2.3(0).

*Case B.* $E(f) \cap E(f_3) = \{x_j x_{j+1}\}$, $E(f) \cap E(f_2) = \{x_{j+1} x_{j+2}\}$, and $E(f) \cap E(f_1) = \{x_{j+2} x_{j+3}\}$. Then $\partial f_3 = x_j x_{j+1} w a b x_j$ where $(a, b) \in \{(u_2, u_3), (u_3, u_4)\}$.

* *Subcase B.1:* $e = u_3 u_4$, so $u_4 x_j \in E(G)$. Since $u_4$ is cubic with third neighbor $u_3$ on the $f$-side of the cycle $C' := x_3 \dots x_j u_4 x_3$, if $q_2 \ge 2$ then $\{x_3, x_j\}$ is a 2-cut separating $x_4$ from $x_2$, contradicting 3-connectivity. If $q_2 = 1$, then $C' = x_3 x_j u_4 x_3$ has empty interior (else $\{x_3, x_j\}$ is a 2-cut), making $C'$ a 3-face adjacent to the 6-face $g_2$, contradicting 2.3(3) since $g_2$ is already adjacent to $g_1$.
* *Subcase B.2:* $e = u_2 u_3$, so $w u_2, u_3 x_j \in E(G)$. Combining the $q_1$-edge path $x_{j+3} \dots x_1$ along $f$ with the following $(x_{j+3}, x_1)$-paths yields simple cycles of lengths $q_1 + d$ for every $d \in \{6, \dots, 12\}$:
  * $d = 6$: $x_{j+3} x_{j+2} x_{j+1} w u_2 u_1 x_1$ (excludes $q_1 \in \{2, 10\}$),
  * $d = 7$: $x_{j+3} x_{j+2} x_{j+1} w u_2 u_1 x_2 x_1$ (excludes $q_1 \in \{1, 9\}$),
  * $d = 8$: $x_{j+3} v z_2 z_1 w u_2 u_1 x_2 x_1$ (excludes $q_1 = 8$),
  * $d = 9$: $x_{j+3} x_{j+2} v z_2 z_1 w u_2 u_1 x_2 x_1$ (excludes $q_1 = 7$),
  * $d = 10$: $x_{j+3} x_{j+2} x_{j+1} w u_2 u_3 u_4 x_3 x_2 u_1 x_1$ (excludes $q_1 = 6$),
  * $d = 11$: $x_{j+3} v z_2 z_1 w u_2 u_3 u_4 x_3 x_2 u_1 x_1$ (excludes $q_1 = 5$),
  * $d = 12$: $x_{j+3} x_{j+2} v z_2 z_1 w u_2 u_3 u_4 x_3 x_2 u_1 x_1$ (excludes $q_1 = 4$).

  Hence $q_1 \in \{3, 11, 12\}$. Since $q_1 + q_2 \in \{4, 5, 12, 13\}$ and $q_2 \ge 1$, this forces $q_2 \in \{1, 2, 9, 10\}$. Combining $x_3 \dots x_j$ along $f$ with $x_j u_3 u_4 x_3$ (length $q_2 + 3 = 4$ when $q_2 = 1$), $x_j u_3 u_2 u_1 x_1 x_2 x_3$ (length $q_2 + 6 \in \{8, 16\}$ when $q_2 \in \{2, 10\}$), or $x_j x_{j+1} w u_2 u_1 x_1 x_2 x_3$ (length $q_2 + 7 = 16$ when $q_2 = 9$) yields a 4-, 8-, or 16-cycle, contradicting 2.3(0). $\square$
 
**Lemma 3.6.** Under Hypothesis A, let $c_1, c_2 \in \Pi_f$ be distinct, and suppose that $P(c_1)$ and $P(c_2)$ are disjoint. Then $c_1$ and $c_2$ are disjoint provided that one of the following conditions holds:
1. $t(c_1)=(6,3,6,5)$ and $t(c_2)\in\{(3,6),(3,6,5)\}$.
2. $t(c_1)=(3,6,6,3)$ and $t(c_2)\in\{(6,3,6), (3,6,6,3), (3,6,6,3,6,6,3)\}$.
3. $t(c_1)\in\{(3,5,6,3), (3,6,5,6,3)\}$ and $t(c_2)\in\{(3,5),(3,6)\}$.
4. $t(c_1)=(6,3,6,6,3)$ and $t(c_2)\in\{(6,3,6),(3,6,6,3)\}$.

*Proof.* Let $F(c_1)=\{f_1,\ldots,f_l\}$ such that $l=|F(c_1)|$. Assume, without loss of generality, that $E(f)\cap E(f_i)=\{x_ix_{i+1}\}$ for $1\le i\le l$. By symmetry, we may assume that if $c_1$ is of type $(a_1,\ldots,a_l)$, then $|f_i|=a_i$, for $1\le i\le l$. We prove Item (1). Items (2)–(4) are proved in a similar way.
 
Assume for a contradiction that (1) holds, but $V(c_1)\cap V(c_2)\ne\emptyset$. Let $g\in F(c_2)$ such that $V(g)\cap V(c_1)\ne\emptyset$. Clearly, disjointness of $P(c_1)$ and $P(c_2)$ imply that $F(c_1)\cap F(c_2)=\emptyset$. We may also assume that $|g|\ne 3$. For if $|g|=3$, then it must be that $V(g)\cap V(f_4)\ne\emptyset$. But then we get a contradiction to 1.3, unless $f_4$ and $g$ are consecutive on $f$. But this is impossible as $P(c_1)$ and $P(c_2)$ are disjoint.
 
First we describe the settings. Let $u_1,\ldots,u_4\subseteq V(f_1)$ such that $u_1x_1, u_4x_2\in E(f)$ and $u_iu_{i+1}\in E(f_1)$, $1\le i\le 3$. Let $u_4, u_3, u_5, u_6\subseteq V(f_3)$ such that $u_6x_4, u_3u_5, u_5u_6\in E(f_3)$. Let $u_7, u_8\subseteq V(f_4)$ such that $u_6u_7, u_7u_8, u_8x_5\in E(f_4)$. Let $g_1, g_2\in F(G)$ and if $t(c_2)=(3,6,5)$ let also $g_3\in F(G)$ so that: $g_2$ or $g_1, g_2, g_3$ (if $g_3$ is defined) are consecutive on $f$, $F(c_2)\subseteq\{g_1, g_2, g_3\}$, $|g_1|=3$, $|g_2|=6$, and if $t(c_2)=(3,6,5)$, then $|g_3|=5$.
 
We may assume that $|V(g)\cap V(c_1)|\ne 2$. For if $|V(g)\cap V(c_1)|=2$, then $E(g)\cap E(c_1)\in\{u_1u_2, u_7u_8\}$, and $|g|\in\{5,6\}$, $c_1\cup g\subseteq G$ contains a 16-cycle. Hence, $|V(g)\cap V(c_1)|\ge 3$. Since $g\ne g_1$ and $P(c_1)$ and $P(c_2)$ are disjoint, we see that $|V(g)\cap V(c_1)|=3$. By 1.3 and as $u_3$ and $u_6$ are 3-vertices in $G[E(c_1)]$, then $V(g)\cap V(c)=\{u_2,u_3,u_5\}$ or $V(g)\cap V(c)=\{u_5,u_6,u_7\}$. We see that $g_2$ and $c_1$ are disjoint (for otherwise $c_1\cup g_1\cup g_2$ contains a 16-cycle). Hence, if $t(c_2)=(3,6)$ the claim follows. If $t(c_2)=(3,6,5)$ then by 2.3(2), $V(g_3)\cap V(c_1)=\{u_2,u_3,u_4\}$. But then, by 2.2(1), $g_3\cup g_2\cup f_3\cup f_4$ contains a 16-cycle; a contradiction. This contradiction concludes the proof. $\square$
 
---
 
By the definition of $\mathfrak{S}_{\text{all}}$ and $\Pi_f$ we have the following:
 
**Lemma 3.7.** Let $c_1, c_2\in\Pi_f$ be distinct and suppose $V(c_1)\cap V(c_2)\ne\emptyset$. Then, $F(c_2)\not\subseteq F(c_1)$ and there exists $g\in F(c_2)\setminus F(c_1)$, $|g|\in\{3,5,6,9\}$, so that $V(c_1)\cap V(g)\ne\emptyset$.
 
---
 
**Lemma 3.8.** Under Hypothesis A, let $c_1, c_2\in\Pi_f$ be distinct, and suppose $t(c_1)\in\mathfrak{S}_C^5$. Then $c_1$ and $c_2$ are disjoint.
 
*Proof.* We shall assume that $t(c_1)=(6^65^66)$, as the proof when $t(c_1)=(6^{656}6)$ is resolved using similar arguments.
 
Assume for a contradiction that $t(c_1)=(6^65^66)$ but $V(c_1)\cap V(c_2)\ne\emptyset$. Let $F(c_1)=\{f_1,\ldots,f_5\}$ such that $\operatorname{Chain}(c_1)=\{f_1,f_2,f_3\}$, $|f_1|=|f_3|=|f_4|=|f_5|=6$ and $|f_2|=5$. Let $g\in F(c_2)$ as exists by 3.7. We may assume that $|g|\in\{5,6\}$, for by 1.3 and 2.2(1), $|g|\ne 9$ and $|g|\ne 3$. Let $f'\in\{f_1,f_3,f_4,f_5\}$ so that $g$ and $f'$ are adjacent.
 
Suppose $|g|=5$. Observe that $g$ must be disjoint from at least one 6-face $f''\in\{f_1,f_3,f_4,f_5\}\setminus\{f'\}$. But then $g\cup f'\cup f_2\cup f''$ contains a 16-cycle; a contradiction.
 
Suppose $|g|=6$. Since $t(c_2)\in\mathfrak{S}_{\text{all}}$, by inspection of $\mathfrak{S}_{\text{all}}$, there exists $g_1\in F(c_2)$, so that $|g_1|\in\{3,5\}$, and $g$ and $g_1$ are adjacent. Clearly $g_1\ne f_2$, and we may further assume that $g_1$ is disjoint from $c_2$, for otherwise, a contradiction is obtained as in the previous case above with $g_1$ playing the role of $g$. If $|g_1|=5$ then $g\cup g_1\cup f'\cup f_2$ contains a 16-cycle. If $|g_1|=3$, then it is straightforward to verify that $c_2\cup g\cup g_1$ contains a 16-cycle. Hence, both cases lead to a contradiction. $\square$
 
---
 
**Lemma 3.9.** Under Hypothesis A, let $c_1, c_2 \in \Pi_f$ be distinct and suppose $t(c_1) = (6^{\underline{9}}6)$. Then $c_1$ and $c_2$ are disjoint, unless $t(c_2) = (3)$ and then $P(c_1)$ and $P(c_2)$ are disjoint.

*Proof.* Let $F(c_1) = \{f_1, \ldots, f_4\}$ such that $|f_1| = |f_2| = 6$, $|f_3| = 3$, and $|f_4| = 9$. If $t(c_2) = (3)$, then the claim follows by 2.3(3) and the fact that by the definition of $\Pi_f$, $F(c_2) \not\subseteq F(c_1)$.

Hence we may assume that $t(c_2) \ne (3)$. Assume for a contradiction that $V(c_1) \cap V(c_2) \ne \emptyset$. Let $g \in F(c_2) \setminus F(c_1)$ as exists by 3.7. By 2.11, $|g| = 3$. By 2.3(3), $V(g) \cap V(c_1) = V(g) \cap V(f_4)$. As $t(c_2) \ne (3)$, there exists $g_1 \in F(c_2)$, $|g_1| \in \{5, 6\}$, such that $g_1$ and $g$ are adjacent. As $g \notin F(c_1)$, then by 2.3(3), $g_1 \notin F(c_1)$. As $g$ is a $3$-face, $g_1$ and $f_4$ are adjacent. But then $V(c_1) \cap V(g_1) \ne \emptyset$, contradicting 2.11. $\square$
 
---
 
**Lemma 3.10.** Under Hypothesis A, let $c_1, c_2\in\Pi_f$ be distinct, and suppose that $t(c_1)=(3,5^3)$. Then, $c_1$ and $c_2$ are disjoint.
 
*Proof.* Suppose not. Let $g\in F(c_2)$ as exists by 3.7. By 2.3(1,5,6), $|g|=9$. By 1.3, there is a cluster of $f$, $c':=g\cup c_1\in\{(9,3,5^3), (3,5^3,9)\}$, so that $t(c')\in\mathfrak{S}_{\text{all}}$ and $F(c_1)\subseteq F(c')$; contradicting the definition of $\Pi_f$. $\square$
 
---
 
**Lemma 3.11.** Under Hypothesis A, let $c_1, c_2 \in \Pi_f$ be distinct and suppose $t(c_1) \in \mathfrak{S}^9$ *(which includes $\mathfrak{S}_C^9$)*. Then $c_1$ and $c_2$ are disjoint, unless one of the following holds:
- $t(c_1) = (5, 9, 3, 5^3)$; and then $P(c_1)$ and $P(c_2)$ are disjoint, and if $c'$ is the sub-cluster of $c_1$ of type $(9, 3, 5^3)$, then $c'$ and $c_2$ are disjoint.
- $t(c_2) = (5)$; and then $P(c_1)$ and $P(c_2)$ are disjoint.

*Proof.* Assume for a contradiction $V(c_1) \cap V(c_2) \ne \emptyset$. By 3.8, 3.9, and 3.10, $t(c_2) \notin \mathfrak{S}_C^3 \cup \mathfrak{S}_C^5 \cup \mathfrak{S}_C^{6^*}$.

**Case 1.** Suppose
$$t(c_1) \in T_1 := \{(9,3,5,3), (3,9,3,5,3), (3,9,5^3,3), (3,9,3,5^3), (5^3,3,9,3,5^3), (5^3,3,9,5,9,3,5^3)\}$$
By 2.2(1), 2.3 and the definition of $\Pi_f$, it can be easily verified that
(1.i) $c_1$ is disjoint from $f'$, for any $f'\in F(G)\setminus F(c_1)$ with $|f'|\in\{5,6,9\}$.
By (1.i), $t(c_2)\ne(5)$. Let $g\in F(c_2)$ as exists by 3.7. By (1.i), $|g|=3$. If $t(c_2)=(3)$, then $F(c_2)=\{g\}$ and $g$ is adjacent to $f$. Hence, by 1.3, $g$ and $F(c_1)$ are consecutive on $f$. By 2.3(1), we deduce that $t(c_1)=(9,3,5,3)$. But then by 3.1 and 2.3(1), $c':=g\cup c_1$ is a cluster of $f$, $F(c_1)\subseteq F(c')$, and $t(c')=(3,9,3,5,3)\in\mathfrak{S}_{\text{all}}$; contradicting the definition of $\Pi_f$. If $t(c_2)\ne(3)$, then $|F(c_2)|\ge 2$. By inspection of $\mathfrak{S}_{\text{all}}$, there is $g_1\in F(c_2)$ such that $|g_1|\in\{5,6\}$, $g$ and $g_1$ are adjacent and $g_1$ and $f$ are adjacent. We see that $g_1\notin F(c_1)$; for otherwise $|g_1|=5$ and by 2.3(1), it must be that $g\in F(c_1)$, contradicting the definition of $g$. Hence, $g_1\notin F(c_1)$. But $g$ being a 3-face intersecting both $c_1$ and $g_1$ implies that $V(g_1)\cap V(c_1)\ne\emptyset$; contradicting (1.i).
 
**Case 2.** Suppose that: $t(c_1)\in T_2 := \{(5,3,9,3,5), (5,3,9,3,5^3)\}$.
As in Case (1), we first see that
(2.i) $c_1$ is disjoint from $f'$, for any $f'\in F(G)\setminus F(c_1)$, with $|f'|\in\{5,6\}$.
By (2.i), $t(c_2)\ne(5)$. We may assume that $t(c_2)\notin T_1$ (for otherwise the proof proceeds as in Case (1), with $c_2$ playing the role of $c_1$).
Let $g\in F(c_2)$ as exists by 3.7. By (2.i), $|g|=3$ or $|g|=9$. If $|g|=3$ the proof follows by the same arguments as in Case (1). Hence, assume that $|g|=9$. By 2.3(5), we see that $g$ and $F(c_1)$ must be consecutive on $f$. Hence, there is $f_1\in F(c_1)$ with $|f_1|=5$, so that $g$ and $f_1$ are consecutive on $f$. By the definition of $\Pi_f$ and 2.3(0), we deduce that $f_1$ is adjacent to exactly one 3-face of $G$ (which is in $F(c_1)$). $g\in F(c_2)$ being a 9-face consecutive on $f$ with the 5-face $f_1$ and the assumption that $t(c_2)\notin T_1$, imply that $t(c_2)\in\{(5,9,3,5^3), (9,3,5^3), (9,3,6)\}$. Let $f_2\in F(c_1)$ such that $|f_2|=3$ and $f_1$ and $f_2$ are consecutive on $f$. Note that it is possible that $f_1\in F(c_2)$. Still we easily see that $c_1\cup f_1\cup f_2\subseteq G$ contains a 16-cycle, a contradiction.
 
**Case 3.** Suppose $t(c_1)=(9,3,5^3)$. As in Case (1), we first see that
(3.i) $c_1$ is disjoint from $f'$, for any $f'\in F(G)\setminus F(c_1)$ with $|f'|\in\{6,9\}$.
Let $F(c_1)=\{f_1,\ldots,f_4\}$ such that $|f_1|=9$, $|f_2|=|f_4|=3$ and $|f_3|=5$, and $\operatorname{Chain}(c_1)=\{f_1,f_2,f_3\}$. Let $g\in F(c_2)$ as exists by 3.7. By (3.i), $|g|=5$ or $|g|=3$.
 
**Case 3.1.** Suppose $|g|=5$. If $t(c_2)=(5)$ but $V(P(c_1))\cap V(P(c_2))\ne\emptyset$, then by 2.3(2), $c':=g\cup c_1$ is a cluster of $f$, $F(c_1)\subseteq F(c')$ and $t(c')=(5,9,3,5^3)\in\mathfrak{S}_{\text{all}}$, contradicting the definition of $\Pi_f$. Suppose then that $t(c_2)\ne(5)$. We may assume that $t(c_2)\ne(5,9,3,5^3)$ for otherwise it can be verified that $c':=c_1\cup c_2$ is a cluster of $f$, $F(c_1)\subseteq F(c')$ and $t(c')\in\{(5,9,3,5^3), (5^3,3,9,5,9,3,5^3)\}\subseteq\mathfrak{S}_{\text{all}}$, contradicting the definition of $\Pi_f$. Hence, by inspection of $\mathfrak{S}_{\text{all}}$ there is $g_1\in F(c_2)$ so that $g$ and $g_1$ are adjacent, $g_1$ and $f$ are adjacent, and $|g_1|\in\{3,6\}$. If $|g_1|=6$, then by (3.i), $g_1$ and $c_1$ are disjoint but since $g$ is a 5-face, then by 2.3(4), $V(g)\cap V(c_1)=V(g)\cap V(f_1)$, and the faces $g, f_1$ and $f_3$ contradict 2.2(1). If $|g_1|=3$ then by 2.3 and 2.2(1), $g_1$ and $f_1$ are adjacent, and then also consecutive. But then $c':=c_1\cup g_1$ is a cluster of $f$, $F(c_1)\subseteq F(c')$ and $t(c')=(3,9,3,5^3)\in\mathfrak{S}_{\text{all}}$ contradicting the definition of $\Pi_f$.
 
**Case 3.2.** Suppose $|g|=3$. By the same arguments as in previous cases, we may assume that $g$ is not adjacent to $f$, and that $g$ is not adjacent to a 6-face. We conclude that $t(c_2)\in\mathfrak{S}_C^9$. By Cases (1, 2) and the definition of $\mathfrak{S}_C^9$, it follows that $t(c_2)=(9,3,5^3)$. Then, it is easily seen that $c':=c_1\cup c_2$ is a cluster of $f$, $F(c_1)\subseteq F(c')$ and $t(c')=(5^3,3,9,3,5^3)\in\mathfrak{S}_{\text{all}}$ contradicting the definition of $\Pi_f$.
 
**Case 4.** Suppose $t(c_1)\in\{(3,9,3,5), (9,3,6), (3,9,3,6)\}$. The proof in this case follows by similar arguments as in Cases (1, 3).
 
**Case 5.** Suppose $t(c_1)=(5,9,3,5^3)$ and that $V(c_2)\cap V(c')\ne\emptyset$ or that $V(P(c_1))\cap V(P(c_2))\ne\emptyset$. Let $F(c_1)=\{f_1,\ldots,f_5\}$ such that $|f_1|=|f_4|=5$, $|f_2|=9$ and $|f_3|=|f_5|=3$ and $\operatorname{Chain}(c_1)=\{f_1,f_2,f_3,f_4\}$. If $V(c_2)\cap V(c')\ne\emptyset$, then let $g\in F(c_2)\setminus F(c_1)$ so that $V(g)\cap V(c_1)\ne\emptyset$. But then it is easily seen that $c_1\cup g$ contains a 16-cycle. Hence, $V(c_2)\cap V(c')=\emptyset$. If $V(P(c_1))\cap V(P(c_2))\ne\emptyset$, then there is (as in Case (2)) $g\in F(c_2)\setminus F(c_1)$, so that $g$ and $f_1$ are consecutive on $f$. But then it is only possible that $|g|=9$, for otherwise we can find a 16-cycle in $c_1\cup g\subseteq G$. Now since $c_2$ contains a 9-face, by 3.9 and Cases (1, 4), $t(c_2)=(5,9,3,5^3)$. But then we deduce that $c:=c_1\cup c_2$ is a cluster of $f$ of type $(5^3,3,9,5,9,3,5^3)$ containing $c_1$, contradicting the definition of $\Pi_f$. $\square$
 
---
 
The following is verified by inspection.
 
**Lemma 3.12.** If $c_1, c_2\in\Pi_f$ are distinct and $t(c_1), t(c_2)\in\mathfrak{S}_S\cup\mathfrak{S}_C^6$, then $\operatorname{Chain}(c_1)\ne \operatorname{Chain}(c_2)$.
 
---
 
**Lemma 3.13.** Under Hypothesis A, let $c_1, c_2 \in \Pi_f$ be distinct and suppose that $t(c_1) \in \mathfrak{S}_C^6$.

- **(i)** Suppose that $t(c_1) = (6^{\underline{3}}6)$. Then $\operatorname{Chain}(c_1)$ and $c_2$ are disjoint.
- **(ii)** If $t(c_1) \in \mathfrak{S}_C^6 \setminus \{(6^{\underline{3}}6)\}$, then $c_1$ and $c_2$ are disjoint.

*Proof.* **(i)** It suffices to show that $P(c_1)$ and $P(c_2)$ are disjoint (the proof then follows by the same arguments as presented in the proofs of 2.10 and 2.9). We may assume that $t(c_2) \notin (\mathfrak{S}_C^3 \cup \mathfrak{S}^9 \cup \mathfrak{S}_C^5 \cup \mathfrak{S}_C^{6^*})$, for otherwise the claim follows by 3.11, 3.8, 3.9, and 3.10.

Now assume for a contradiction that $V(P(c_1)) \cap V(P(c_2)) \ne \emptyset$. By 3.12, $\operatorname{Chain}(c_1) \ne \operatorname{Chain}(c_2)$. Hence there is $g \in \operatorname{Chain}(c_2)$ such that $g \notin F(c_1)$ and $V(g) \cap V(P(c_1)) \ne \emptyset$. By inspection of $t(c_2)$, we see that $|g| \in \{3, 5, 6\}$. By 2.3(0), we may also assume that $g$ and $\operatorname{Chain}(c_1)$ are consecutive on $f$.

By symmetry we may assume that $E(g) \cap E(f) = \{x_k x_1\}$ (the case in which $E(g) \cap E(f) = \{x_{l+1} x_{l+2}\}$ is symmetric due to the symmetry of $c_1$). Let $F(c_1) = \{f_1, \ldots, f_4\}$ such that $\operatorname{Chain}(c_1) = \{f_1, f_2\}$ and $|f_3| = 3$. By 2.3(3), $|g| \ne 3$.

We may assume that $|g| \ne 5$, for otherwise by 2.5, $c' = g \cup c_1$ is a cluster of $f$ of type $(6^{\underline{3}}6, 5)$ (up to reversal) such that $F(c_1) \subseteq F(c')$, contradicting the definition of $\Pi_f$.

Hence $|g| = 6$. As $t(c_2) \in \mathfrak{S}_{\text{all}} \setminus (\mathfrak{S}_C^3 \cup \mathfrak{S}^9 \cup \mathfrak{S}_C^5 \cup \mathfrak{S}_C^{6^*})$, by inspection of $\mathfrak{S}_{\text{all}}$ there is a $3$-face $g_1 \in F(c_2)$ such that $g$ and $g_1$ are adjacent.

If $g_1$ is adjacent to $f$, then $E(f) \cap E(g_1) = \{x_{k-1} x_k\}$. By 2.5 and 2.3(3), $c' = g \cup g_1 \cup c_1$ is a cluster of $f$ of type $(6^{\underline{3}}6, 6, 3)$ (up to reversal) with $F(c_1) \subseteq F(c')$, contradicting the definition of $\Pi_f$.

If $g_1$ is not adjacent to $f$, then as $g \notin F(c_1)$, $g_1 \ne f_3$. By inspection of $t(c_2)$, we see that $t(c_2) \in \mathfrak{S}_C^6$, and thus there is a $6$-face $g_2 \in F(c_2)$ such that $g, g_1$, and $g_2$ are pairwise adjacent and $g_2$ is adjacent to $f$. As $g_1 \ne f_3$, by 2.3(3) we have $g_2 \ne f_1$. But then, using 2.5 and 1.3, we can easily verify that $f_1 \cup f_2 \cup f_3 \cup g \cup g_1 \cup g_2 \subseteq G$ contains a $4$-, $8$-, or $16$-cycle; a contradiction.

**(ii)** Suppose that $t(c_1) \in \mathfrak{S}_C^6 \setminus \{(6^{\underline{3}}6)\}$, and assume for a contradiction that $V(c_1) \cap V(c_2) \ne \emptyset$. We assume that $t(c_1) = (6^{\underline{3}}6, 5)$, for if $t(c_1) \in \{(6^{\underline{3}}6, 5, 3), (6^{\underline{3}}6, 6, 3)\}$ then the proof follows by similar arguments. Let $F(c_1) = \{f_1, \ldots, f_5\}$ such that $\operatorname{Chain}(c_1) = \{f_1, f_2, f_3\}$, $|f_1| = |f_2| = |f_5| = 6$, $|f_3| = 5$, and $|f_4| = 3$. Let $g$ be as exists by 3.7. By 2.9(1) and 2.8, $|g| \notin \{5, 6, 9\}$. Hence $|g| = 3$. By 2.3(4), $V(g) \cap V(c_1) \subseteq V(f_3) \setminus V(f_2)$. Now, if $g$ is adjacent to $f$, then $c' = g \cup c_1$ is a cluster of $f$ of type $(6^{\underline{3}}6, 5, 3)$ and $F(c_1) \subseteq F(c')$, contradicting the definition of $\Pi_f$. If $g$ is not adjacent to $f$, we see that $t(c_2) \in \mathfrak{S}_C^9 \cup \mathfrak{S}_C^3$, contradicting the definition of $c_2$. $\square$
 
---
 
We conclude this section with the following lemma, which can be verified using 1.3 and 2.3(0). The "pseudoclusters" $(3,9)$ and $(3,10)$ that appear in the lemma are defined in a natural way. (However, they do not belong to $\mathfrak{S}_{\text{all}}$.)
 
**Lemma 3.14.** Let $c_1, c_2$ be distinct clusters of $f$ such that $c_2\in\Pi_f$ and $F(c_1)\not\subseteq F(c_2)$.
1. Suppose $t(c_1)=(3,9)$ and $t(c_2)\in\{(3,5^3), (3,5,6,3), (6,3,6), (3,9,3,5^3)\}$. Then $c_1$ and $c_2$ are disjoint.
2. Suppose $t(c_1)=(3,10)$ and $t(c_2)=(6,3,6)$. Then $c_1$ and $c_2$ are disjoint.

*Proof.* Write $F(c_1) = \{t_1, g\}$ with $|t_1| = 3$ and $|g| \in \{9, 10\}$ consecutive on $f$. Assume for a contradiction that $V(c_1) \cap V(c_2) \ne \emptyset$. By Lemma 1.3, any two distinct intersecting faces share a unique edge, and every cycle contradiction below violates Corollary 2.3(0) (no 4-, 8-, or 16-cycles).

**(2) $t(c_1) = (3, 10)$ and $t(c_2) = (6, 3, 6)$.** Let $F(c_2) = \{h_1, h_2, h_3\}$ with $|h_1| = |h_3| = 6$ and $|h_2| = 3$.
1. $F(c_1) \cap F(c_2) = \emptyset$: $|g| = 10 \notin \{3, 6\}$, and $h_2$'s only three adjacent faces are $f, h_1, h_3$, so $t_1 \ne h_2$.
2. $t_1 \cap c_2 = \emptyset$: $t_1$ cannot touch $h_2$ (Corollary 2.3(1)) or $h_1, h_3$ (Corollary 2.3(3), since $h_1, h_3$ already touch $h_2$).
3. Thus $g$ touches $c_2$. Since $h_2$'s only neighbors are $f, h_1, h_3$, $g$ cannot touch $h_2$; by symmetry, $g$ is adjacent to $h_1$.
4. In $G^*$, the four distinct faces $\{t_1, g, h_1, h_2\}$ have edges $t_1 g, g h_1, h_1 h_2$ and no others ($t_1 h_1$ by 2.3(3), $t_1 h_2$ by 2.3(1), $g h_2$ as above), so they induce a dual tree. By Lemma 2.2(1), $3 + 10 + 6 + 3 = 22 = 2(4 - 1) + 16$ gives a 16-cycle, a contradiction.

**(1) $t(c_1) = (3, 9)$.**

* **Case 1a: $t(c_2) = (3, 5^3)$.** Use §8.3 labels: $h_1 = 021$, $h_2 = 24531$, $h_3 = 356$, base $P(c_2) = 024$.
  * If $t_1 \in F(c_2)$, then $t_1 = h_1$ (as $h_3$ is not on $f$), so $g$ shares $01$ with $h_1$ and by cubicity $13$ with $h_2$ and $36$ with $h_3$. By Lemma 1.3 there are no other intersections, so $g \cup c_2$ is a $(9, 3, 5^3) \in \mathfrak{S}_{\text{all}}$ cluster containing $c_2$, contradicting $c_2 \in \Pi_f$.
  * If $t_1 \notin F(c_2)$, then $t_1 \cap c_2 = \emptyset$ (Corollary 2.3(1) excludes $h_1, h_3$ and every non-$f$ edge of $h_2$, each of which meets $h_1$ or $h_3$). Hence $g$ shares a free edge of $\partial(c_2)$:
    * Sharing any of $01, 13, 36$ forces $g$ to share all three (and no edge of $\{45, 56\}$ by Lemma 1.3), forming $(9, 3, 5^3) \in \mathfrak{S}_{\text{all}}$;
    * Sharing $45$ or $56$ forces $g$ to share both (and no edge of $h_1$ by Lemma 1.3), forming $(9, 5^3, 3) \in \mathfrak{S}_{\text{all}}$.
    Both contradict $c_2 \in \Pi_f$.

* **Case 1b: $t(c_2) = (3, 9, 3, 5^3)$.** Use §8.3 labels: $h_1 = 012$, $h_2 = 1679(12)5432$, $h_3 = 687$, $h_4 = 8(10)(11)97$, $h_5 = 9(11)(12)$.
  * $g \ne h_2$: $h_2$ has only two consecutive neighbors on $f$ ($h_1, h_3$), so $g = h_2$ would force $t_1 \in \{h_1, h_3\} \subseteq F(c_2)$, contradicting $F(c_1) \not\subseteq F(c_2)$.
  * $t_1 \cap c_2 = \emptyset$: $t_1 \ne h_3$ (whose neighbors are $f, h_2, h_4$), and $t_1 = h_1$ or $t_1 \cap h_2 \ne \emptyset$ would make $g$ adjacent to $h_2$, contradicting Corollary 2.3(5) (no adjacent 9-faces). Corollary 2.3(1) rules out $t_1$ touching $h_1, h_3, h_5$, and hence $h_4$.
  * Thus $g$ touches $c_2$. By Corollary 2.3(5), $g \cap h_2 = \emptyset$. However, every non-$f$ outer edge of $c_2$ ($02$ on $h_1$; $11\text{--}12$ on $h_5$; $10\text{--}11$ on $h_4$, which by cubicity forces $11\text{--}12$) is incident to $h_2$, forcing $g$ to touch $h_2$, a contradiction.

* **Case 1c: $t(c_2) = (6, 3, 6)$.** Let $h_1 = x_1 x_2 y u_3 u_2 u_1$, $h_2 = x_2 x_3 y$, $h_3 = x_3 x_4 v_2 v_1 u_3 y$, outer 9-cycle $C_2 = \partial(c_2)$, and 10-cycle $C_{13} = \partial(h_1 \cup h_3)$. As in Part (2), $F(c_1) \cap F(c_2) = \emptyset$, $t_1 \cap c_2 = \emptyset$, and $g \cap h_2 = \emptyset$, so $g$ touches $h_1$ or $h_3$.
  * *Touches only $h_1$ (by symmetry):* $V(g) \cap V(C_2)$ is one edge, so $\partial g \triangle C_2$ is a cycle of length $9 + 9 - 2 = 16$.
  * *Shares $u_2 u_3$ and $u_3 v_1$:* $\partial(g \cup h_1 \cup h_3)$ has length $9 + 10 - 4 = 15$; adding $t_1$ (disjoint from $h_1, h_3$) gives a 16-cycle.
  * *Shares vertex-disjoint edges $e_1 \in E(h_1)$ and $e_3 \in E(h_3)$:* Removing $e_1, e_3$ splits $C_2$ into top path $R_1$ (containing $u_2 u_3 v_1$, length $r_1 \ge 2$) and bottom path $R_2$ (containing $x_1 x_2 x_3 x_4$, length $r_2 \ge 3$) with $r_1 + r_2 = 7$; it splits $\partial g$ into $Q_1$ (length $a \ge 1$) and $Q_2$ (length $b$, containing $E(g) \cap E(f)$ and $E(t_1) \cap E(g)$) with $a + b = 7$. Since $t_1 \cap c_2 = \emptyset$, $E(t_1) \cap E(g)$ is disjoint from $e_1, e_3$, forcing $b \ge 3$. Let $L_1 = a + r_1$ and $L_2 = b + r_2 = 14 - L_1 \ge 6$. Then $Q_1 \cup R_1$ ($L_1$), $Q_2 \cup R_2$ ($L_2$), and $Q_2 \cup R_2'$ via $h_2$ ($L_2 + 1$) immediately give a 4- or 8-cycle for $L_2 \in \{6, 7, 8, 10\}$. Remaining values:
    * $L_2 = 11$ ($L_1 = 3$): since $r_1 \ge 2$, $(a, r_1) = (1, 2)$, so $Q_1 \cup e_1 \cup R_2 \cup e_3$ is an 8-cycle.
    * $L_2 = 9$ ($L_1 = 5$): since $r_2 \le 5$ and $b \ge 3$, $(b, r_2) \in \{(4, 5), (5, 4), (6, 3)\}$. For $(4, 5)$, $Q_2 \cup e_1 \cup R_1 \cup e_3$ is an 8-cycle; for $(5, 4)$, $Q_1 \cup e_1 \cup R_2 \cup e_3$ is an 8-cycle; for $(6, 3)$, $e_1 = x_1 u_1$, $e_3 = x_4 v_2$, and $Q_1 = u_1 v_2$, giving the 8-cycle $u_1 v_2 x_4 x_3 x_2 y u_3 u_2 u_1$.

* **Case 1d: $t(c_2) = (3, 5, 6, 3)$.** Use §8.3 labels: $h_1 = 012$, $h_2 = 14532$, $h_3 = 489765$, $h_4 = 8(10)9$, $P(c_2) = 0148(10)$, outer 11-cycle $C_2 = \partial(c_2)$. If $t_1 \notin F(c_2)$, then $t_1 \cap c_2 = \emptyset$ (Corollary 2.3(1) rules out $h_1, h_4$; 2.3(3) rules out $h_3$; and $h_2$'s free edges $23, 35$ meet $h_1$ or $h_3$). Thus in every case $g$ shares an edge with $C_2$:
  * *$g$ shares only $67$:* $\{g, h_3, h_2\}$ induces a dual tree with $9 + 6 + 5 = 20 = 2(2) + 16$, giving a 16-cycle by Lemma 2.2(1).
  * *$g$ shares $35$ and $56$:* By Lemma 1.3, $g$ shares no other edge with $h_2, h_3$, hence none with $h_1, h_4$, so $\partial(g \cup c_2)$ has length $9 + 11 - 4 = 16$.
  * *$g$ shares $02$ and $23$ (covers $t_1 = h_1$):* By Lemma 1.3 (and $|f| \ge 9$), $g$ cannot also share $9\text{--}10$ or $35$. If $g$ misses $h_3$, then $\partial(g \cup c_2)$ has length $9 + 11 - 4 = 16$. Otherwise $g$ shares $56$ or $67$, splitting the remaining 6 edges of $g$ into paths $Q_1, Q_2$ of lengths $a + b = 6$:
    * *Shares $56$* ($Q_1: 3 \to 5$, $Q_2: 6 \to 0$; $a \ge 2$ as $35 \in E(G)$): $a = 3 \implies Q_1 \cup 53$ is a 4-cycle; $a = 2, 4, 5 \implies Q_2$ closes an 8-cycle with $01456$, $0148976$, or $0148(10)976$.
    * *Shares $67$* ($Q_1: 3 \to 6$, $Q_2: 7 \to 0$): $a = 1 \implies 367984123$ (8-cycle); $a = 2 \implies Q_1 \cup 653$ (4-cycle); $a = 3 \implies Q_1 \cup 654123$ (8-cycle); $a = 4, 5 \implies Q_2$ closes an 8-cycle with $0148(10)97$ or $02148(10)97$.
  * *$g$ shares $79$ and $9\text{--}10$ (covers $t_1 = h_4$):* As above, $g$ misses $h_1$ and $56, 67$. If $g$ misses $35$, $\partial(g \cup c_2)$ is a 16-cycle. If $g$ shares $35$, splitting $g$ into $Q_1(7 \to 5)$ and $Q_2(3 \to 10)$ ($a + b = 6$): $a = 1 \implies 753214897$ (8-cycle); $a = 2 \implies Q_1 \cup 567$ (4-cycle); $a = 3 \implies Q_1 \cup 548(10)97$ (8-cycle); $a = 4 \implies Q_1 \cup 54897$ (8-cycle); $a = 5 \implies 3(10)9841023$ (8-cycle). $\square$

---
 
## 4. Extending a Cycle
 
For a subgraph $H \subseteq G$ let $\Delta_H \subseteq \mathbb{N}^\ast$ be the set of all lengths of cycles of $H$, that is $x \in \Delta_H$ if and only if $H$ contains a cycle of length $x$. ($\mathbb{N}^\ast$ is the set of non-negative integers.) For integers $x$ and $y$, with $x \le y$, let $[x, y] = \{x, x+1, \dots, y\}$.
 
Let $c \in \Pi_f$, for some $f \in F(G)$ and let $S = c \cup f$. Below a set $\Omega_S \subseteq \mathbb{N}^\ast$ is defined so that $|f| + \Omega_S \subseteq \Delta_S$ (that is, for every $\omega \in \Omega_S$, $|f| + \omega \in \Delta_S$).
 
**Lemma 4.1.** Under Hypothesis A, let $c \in \Pi_f$ and $S = f \cup c$. Then:
1. If $t(c) = (3)$, set $\Omega_S := \{0, 1\}$.
2. If $t(c) = (5)$, set $\Omega_S := \{0, 3\}$.
3. If $t(c) \in \{(3, 5), (3, 5, 3)\}$, set $\Omega_S := [0, 3]$.
4. If $t(c) \in \{(3, 6), (6, 3, 6)\}$, set $\Omega_S := [0, 4] \setminus \{2\}$.
5. If $t(c) = (3, 5^3)$, set $\Omega_S := [0, 4]$.
6. If $t(c) \in \{(3, 5, 6, 3), (3, 6, 5)\}$, set $\Omega_S := [0, 5] \setminus \{2\}$.
7. If $t(c) = (6, 3, 6, 5)$, set $\Omega_S := [0, 6] \setminus \{2\}$.
8. If $t(c) = (3, 6, 6, 3)$, set $\Omega_S := [0, 6]$.
9. If $t(c) \in \{(6^{\underline{3}}6), (6^{\underline{3}}6, 5), (6^{\underline{9}}6)\}$, set $\Omega_S := \{0, 6\}$.
10. If $t(c) \in \{(6, 3, 6, 5, 3), (3, 9, 3, 5), (5, 3, 9, 3, 5), (9, 3, 6), (3, 9, 3, 6), (5, 9, 3, 5^3), (6^{\underline{3}}6, 5, 3)\}$, set $\Omega_S := [0, 7] \setminus \{2, 5\}$. *(For $(6^{\underline{3}}6, 5, 3)$, the chain faces alone realize all of $[0, 7]$.)*
11. If $t(c) \in \{(9, 3, 5, 3), (3, 9, 3, 5, 3), (9, 3, 5^3), (3, 9, 3, 5^3), (5, 3, 9, 3, 5^3), (3, 6, 5, 6, 3), (6, 3, 6, 6, 3), (9, 5^3, 3)\}$, set $\Omega_S := [0, 8] \setminus \{5\}$.
11b. If $t(c) = (6^{\underline{3}}6, 6, 3)$, set $\Omega_S := [0, 8] \setminus \{2\}$. *(Realized by the chain faces alone, avoiding the upper $6$-face $u$; for $|f| \le 18$, Lemma 2.5(1) gives $V(u) \cap V(f) = \emptyset$, extending this to $[0, 9] \setminus \{2\}$.)*
12. If $t(c) \in \{(3, 9, 5^3, 3), (5^3, 3, 9, 3, 5^3)\}$, set $\Omega_S := [0, 9] \setminus \{2\}$.
13. If $t(c) = (3, 6, 6, 3, 6, 6, 3)$, set $\Omega_S := [0, 10]$.
14. If $t(c) = (5^3, 3, 9, 5, 9, 3, 5^3)$, set $\Omega_S := [0, 14]$.
15. If $t(c) \in \{(6^{656}6), (6^6 5^6 6)\}$, set $\Omega_S := \{0\}$.

For $X \in \mathfrak{S}_{\text{all}}$, let
$$M_X \text{ be the maximal extension value of a cluster of type } X. \tag{1}$$

**Soundness Lemma (Reduction of Lemma 4.1 to finite patch verification).** Under Hypothesis A ($|f| \ge 9$), let $c \in \Pi_f$ have type $X \in \mathfrak{S}_{\text{all}}$ and let $S = f \cup c$. For every $\omega \in \Omega_S$, if the abstract patch $X$ contains a face subset $A \subseteq F(X)$ such that:
1. the symmetric difference $E(P(X)) \triangle \bigoplus_{h \in A} E(\partial h)$ is a simple path $Q$ between the endpoints of $P(X)$ of length $|E(P(X))| + \omega$, and
2. every face $h \in A$ satisfies $V(h) \cap V(f) \subseteq V(P(c))$ in $G$,

then $|f| + \omega \in \Delta_S$.

*Proof.* By inspection of $\mathfrak{S}_{\text{all}}$ (§8.3), $|P(X)| \le 8 < 9 \le |f|$, so $P(c)$ is a proper subpath of $\partial f$. Since $c \cong X$, condition (2) implies $V(Q) \cap V(f) = V(Q) \cap V(P(c)) = \{\text{endpoints of } P(c)\}$. Replacing $P(c)$ on $\partial f$ by $Q$ therefore yields a simple cycle in $S$ of length $|f| - |E(P(c))| + |E(Q)| = |f| + \omega$.

Condition (2) holds automatically for:
* every chain face $h \in \operatorname{Chain}(c)$, by Lemma 1.3 (as $h$ already shares its base edge on $P(c)$ with $f$);
* every bridge $3$-face $b$ of $(6^{\underline{3}}6, \dots)$ or $(6^{\underline{9}}6)$, since $V(b) \subseteq V(\operatorname{Chain}(c)) \setminus V(P(c))$;
* every $5^3$ ear $3$-face $t$ (in $(3, 5^3)$ and $\mathfrak{S}_C^9$), since $t$ shares an edge $ab$ with a chain $5$-face $p \in \operatorname{Chain}(c)$ with $\{a, b\} \cap V(P(c)) = \emptyset$; any vertex in $V(t) \cap V(f)$ would force $t$ to share an edge with $f$ (Lemma 1.3), placing $a$ or $b$ in $V(f)$ and contradicting Lemma 1.3 for $p$ and $f$. $\square$
---

**Lemma 4.2.** Let $x_1, \dots, x_n \in \mathbb{N}^\ast$ such that $1 \le x_i \le 14$ and $x_i \ne 2$ ($i = 1, \dots, n$). Let $y_1, \dots, y_m \in \mathbb{N}^\ast$ such that $4 \le y_i \le 14$ ($i = 1, \dots, m$). For $i = 1, \dots, n$, let $X_i = \{0, 1, 2, \dots, x_i\}$. For $i = 1, \dots, m$, define $Y_i$ as follows:
- If $4 \le y_i \le 5$, set $Y_i = \{0, 1, 2, \dots, y_i\} \setminus \{2\}$.
- If $6 \le y_i \le 14$, set $Y_i = \{0, 1, 2, \dots, y_i\} \setminus \{2, 5\}$.
Let $A = \{a_1, \dots, a_n\} \subseteq \mathbb{N}^\ast$ and $B = \{b_1, \dots, b_m\} \subseteq \mathbb{N}^\ast$. Let $P(A) = \sum_{i=1}^n a_i$ and $P(B) = \sum_{i=1}^m b_i$. Let $r = \sum_{i=1}^n (a_i \cdot x_i) + \sum_{j=1}^m (b_j \cdot y_j)$ and $R = \{0, 1, 2, \dots, r\}$. If $P(A) + P(B) \ge 2$, then each $d \in R$ can be expressed as follows:
$$d = \sum_{i=1}^n \sum_{j=1}^{a_i} \hat{x}_{i, j} + \sum_{i=1}^m \sum_{j=1}^{b_i} \hat{y}_{i, j}, \quad \text{where } \hat{x}_{i, j} \in X_i, \hat{y}_{i, j} \in Y_j.$$

**Lemma 4.2 (corrected).** Let $x_1, \dots, x_n \in \mathbb{N}^\ast$ with $1 \le x_i \le 14$, $x_i \ne 2$, and $y_1, \dots, y_m \in \mathbb{N}^\ast$ with $4 \le y_i \le 14$. Set $X_i := [0, x_i]$, and set:
* $Y_i := [0, y_i] \setminus \{2\}$ if $4 \le y_i \le 6$,
* $Y_i := [0, y_i] \setminus \{2, 5\}$ if $7 \le y_i \le 14$.

For $a_i, b_j \in \mathbb{N}^\ast$ with $N := \sum_{i=1}^n a_i + \sum_{j=1}^m b_j \ge 2$ and $r := \sum_{i=1}^n a_i x_i + \sum_{j=1}^m b_j y_j$, the Minkowski sum of the $N$ sets (with multiplicities $a_i, b_j$) equals $[0, r]$.

*Proof.* List the $N$ summand sets (with multiplicities) as $Z_1, \dots, Z_N$ with maxima $z_1, \dots, z_N$. Note that every $Z_k$ satisfies:
$$0, 1, z_k \in Z_k, \qquad \text{and every } s \in [0, z_k] \setminus Z_k \text{ satisfies } s - 1 \in Z_k.$$
We proceed by induction on $N \ge 2$.

**Base case ($N = 2$).** Without loss of generality assume $z_1 \le z_2$ when both have the same type, or $Z_1 = [0, z_1]$ if at least one is of type $X$. Let $d \in [0, z_1 + z_2]$.
* *If $0 \le d \le z_2$:* If $d \in Z_2$, write $d = 0 + d$. Otherwise $d - 1 \in Z_2$, and since $1 \in Z_1$, write $d = 1 + (d - 1)$.
* *If $z_2 < d \le z_1 + z_2$:* Set $t := d - z_2 \in [1, z_1]$.
  * If $t \in Z_1$ (automatic when $Z_1$ is of type $X$), write $d = t + z_2$.
  * If $t \notin Z_1$, then both $Z_1, Z_2$ are of type $Y$ (so $4 \le z_1 \le z_2$) and $t \in \{2, 5\}$ (with $t = 5$ only when $z_1 \ge 7$). Hence $t + 1 \in \{3, 6\} \subseteq Z_1$. Moreover, $z_2 - 1 \in Z_2$ for every $z_2 \ge 4$ (for $z_2 \in \{4, 5, 6\}$ we have $z_2 - 1 \in \{3, 4, 5\} \subseteq Z_2$, and for $z_2 \ge 7$ we have $z_2 - 1 \ge 6$). Thus $d = (t + 1) + (z_2 - 1) \in Z_1 + Z_2$.

**Induction step ($N \ge 3$).** By the induction hypothesis, $Z_1 + \dots + Z_{N-1} = [0, r']$ with $r' := \sum_{k=1}^{N-1} z_k \ge 2$. Since $[0, r']$ is a full interval containing $\{0, 1\}$ and $Z_N$ satisfies the two properties above, the first case of the base step (with $Z_1 \leftarrow [0, r']$ and $Z_2 \leftarrow Z_N$) gives $[0, r'] + Z_N = [0, r' + z_N]$. $\square$

**Lemma 4.3.** Under Hypothesis A, let $\mathfrak{S} \subseteq \mathfrak{S}_F$ and let $C$ be a set of clusters of $f$ such that:
1. $|C| \ge 2$.
2. For every $c \in C$, $t(c) \in \mathfrak{S}$.
3. If $c_1, c_2 \in C$ are distinct, then $c_1$ and $c_2$ are disjoint, unless $t(c_1) = t(c_2) = (6, 3, 6)$ or $t(c_i) = (5, 9, 3, 5^3)$ ($1 \le i \le 2$). In the latter case $c_{3-i}$ is disjoint from $c_i'$ where $c_i' \subseteq c_i$ is the sub-cluster of $c_i$ of type $(9, 3, 5^3)$.
For every $X \in \mathfrak{S}$, let $S_X = \{c \in C : t(c) = X\}$. Let $L = \sum_{X \in \mathfrak{S}} |S_X| \cdot M_X$, and $G^\ast = f \cup (\bigcup_{c \in C} c)$. Then $\{|f|, |f| + 1, \dots, |f| + L\} \subseteq \Delta_{G^\ast}$.
 
Define a function $\alpha: \mathbb{N} \to \mathbb{N}$ as follows:
$$\alpha(x) = 2^{\lfloor \log_2 x \rfloor + 1}. \tag{2}$$
**Proof of Lemma 4.3.** *(Assuming $C \subseteq \Pi_f$, or at least $P(c_1) \cap P(c_2) = \emptyset$ for distinct $c_1, c_2 \in S_{(6,3,6)}$, so that Lemma 3.4(5) applies.)*

We first replace $C$ by a family $\hat{C} = \{\hat{c} : c \in C\}$ of pairwise vertex-disjoint sub-clusters $\hat{c} \subseteq c$ of $f$:
* For all $c \in S_{(6,3,6)}$, choose the pairwise disjoint $(3, 6)$ sub-clusters $\hat{c} \subseteq c$ guaranteed by Lemma 3.4(5).
* For every $c \in S_{(5,9,3,5^3)}$, let $\hat{c} := c' \subseteq c$ be its sub-cluster of type $(9, 3, 5^3)$.
* For every other $c \in C$, set $\hat{c} := c$.

By hypothesis (3) and Lemma 3.4(5), the clusters in $\hat{C}$ are **pairwise vertex-disjoint**:
* Two clusters in $S_{(6,3,6)}$ have disjoint $\hat{c}$ by Lemma 3.4(5).
* If $c_1 \in S_{(5,9,3,5^3)}$ and $c_2 \in C \setminus \{c_1\}$, then $\hat{c}_1 = c_1'$ is disjoint from $c_2 \supseteq \hat{c}_2$ by hypothesis (3).
* All remaining distinct pairs $c_1, c_2 \in C$ are already disjoint by hypothesis (3), so $\hat{c}_1 \cap \hat{c}_2 = \emptyset$.

In particular, the base paths $P(\hat{c}) \subseteq \partial f$ ($\hat{c} \in \hat{C}$) are pairwise vertex-disjoint. For each $\hat{c} \in \hat{C}$ and each $\omega_{\hat{c}} \in \Omega_{f \cup \hat{c}}$, Lemma 4.1 provides a simple detour path $Q_{\hat{c}} \subseteq \hat{c}$ between the endpoints of $P(\hat{c})$ of length $|E(P(\hat{c}))| + \omega_{\hat{c}}$ that meets $\partial f$ only at those endpoints. Since the clusters $\hat{c} \in \hat{C}$ are pairwise vertex-disjoint, the paths $Q_{\hat{c}}$ are pairwise vertex-disjoint, so simultaneously replacing every $P(\hat{c})$ on $\partial f$ by $Q_{\hat{c}}$ produces a simple cycle in $\hat{G}^* := f \cup \bigcup_{\hat{c} \in \hat{C}} \hat{c} \subseteq G^*$ of length $|f| + \sum_{\hat{c} \in \hat{C}} \omega_{\hat{c}}$. Hence
$$|f| + \sum_{\hat{c} \in \hat{C}} \Omega_{f \cup \hat{c}} \;\subseteq\; \Delta_{\hat{G}^*} \;\subseteq\; \Delta_{G^*}.$$

By inspection of Lemma 4.1, every cluster type $X \in \mathfrak{S}_F$ has $\Omega_{f \cup \hat{c}}$ containing a set $X_i$ or $Y_j$ from Lemma 4.2 (corrected, with $Y_j = [0, y_j] \setminus \{2\}$ for $4 \le y_j \le 6$ and $[0, y_j] \setminus \{2, 5\}$ for $7 \le y_j \le 14$) of maximum $M_{t(\hat{c})}$:
* For $c \in S_{(6,3,6)}$, $t(\hat{c}) = (3,6)$ has $\Omega_{f \cup \hat{c}} = [0, 4] \setminus \{2\} = \Omega_{f \cup c}$ and $M_{(3,6)} = 4 = M_{(6,3,6)}$.
* For $c \in S_{(5,9,3,5^3)}$, $t(\hat{c}) = (9,3,5^3)$ has $\Omega_{f \cup \hat{c}} = [0, 8] \setminus \{5\} \supseteq [0, 8] \setminus \{2, 5\}$ and $M_{(9,3,5^3)} = 8 \ge 7 = M_{(5,9,3,5^3)}$.
* For every other $X \in \mathfrak{S}_F$, $\Omega_{f \cup c}$ directly equals or contains an $X_i$ or $Y_j$ with maximum $M_X$.

Since $|\hat{C}| = |C| \ge 2$, Lemma 4.2 (corrected) implies that the Minkowski sum $\sum_{\hat{c} \in \hat{C}} \Omega_{f \cup \hat{c}}$ contains $[0, \hat{L}]$, where
$$\hat{L} := \sum_{\hat{c} \in \hat{C}} M_{t(\hat{c})} \;\ge\; \sum_{c \in C} M_{t(c)} = L.$$
Therefore $\{|f|, |f| + 1, \dots, |f| + L\} \subseteq |f| + [0, \hat{L}] \subseteq \Delta_{G^*}$. $\square$

**Corollary 4.4.** In the settings of 4.3, $G^\ast$ contains no $2^m$-cycles if and only if $L < \alpha(|f|) - |f|$.
 
For $n \ge 1$, and a set $\{a_0, \dots, a_n\} \subseteq \mathbb{N}^\ast$, define a function $\beta(a_0, \dots, a_n) = m$ where:
1. $m \le \sum_{i=1}^n a_i$.
2. $6 \cdot m \le \alpha(a_0) - a_0$.
3. Subject to (1) and (2), $m$ is maximum.

**Corollary 4.5.** Under Hypothesis A, let $S_X = \{c \in \Pi_f : t(c) = X\}$ for every $X \in \mathfrak{S}_F$, and let $G^\ast = f \cup (\bigcup_{c \in \Pi_f} c)$.
1. If $|\mathfrak{S}_P| \ge 2$, then
$$\sum_{X \in \mathfrak{S}_P} |S_X| \cdot M_X < \alpha(|f|) - |f| - 6 \cdot \beta(|f|, |S_{(6^{\underline{3}}6)}|, |S_{(6^{\underline{3}}6, 5)}|, |S_{(6^{\underline{9}}6)}|)$$
2. If $|\mathfrak{S}_F| \ge 2$ and $k \in \{17, 18\}$, then
$$\sum_{X \in \mathfrak{S}_F} |S_X| \cdot M_X < \alpha(|f|) - |f| - 6 \cdot \beta(|f|, |S_{(6^{\underline{3}}6)}|, |S_{(6^{\underline{3}}6, 5)}|, |S_{(6^{\underline{9}}6)}|)$$
---
 **Proof of Corollary 4.5.**

Let $\mathfrak{S} := \mathfrak{S}_P$ in (1), and $\mathfrak{S} := \mathfrak{S}_F$ (with $k \in \{17, 18\}$, or more generally $k \in \{9, 10, 17, 18\}$) in (2). Set
$$C := \Pi_f(\mathfrak{S}) = \{c \in \Pi_f : t(c) \in \mathfrak{S}\}, \qquad L := \sum_{X \in \mathfrak{S}} |S_X| \cdot M_X,$$
and let $B := S_{(6^{\underline{3}}6)} \cup S_{(6^{\underline{3}}6, 5)} \cup S_{(6^{\underline{9}}6)}$ and $m := \beta(|f|, |S_{(6^{\underline{3}}6)}|, |S_{(6^{\underline{3}}6, 5)}|, |S_{(6^{\underline{9}}6)}|)$.

By definition of $\beta$, we have $0 \le m \le |B|$ and $6m \le \alpha(|f|) - |f|$. Choose $m$ distinct clusters $b_1, \dots, b_m \in B$.

1. **Independent $+6$ detours from $b_1, \dots, b_m$:** For each $b_i \in B$, $\operatorname{Chain}(b_i)$ contains two consecutive $6$-faces $h_i^1, h_i^2$ on $\partial f$. Replacing their $2$-edge subpath $P_i \subseteq P(b_i) \subseteq \partial f$ by the $8$-edge path $Q_i := E(P_i) \triangle E(\partial h_i^1) \triangle E(\partial h_i^2) \subseteq \operatorname{Chain}(b_i)$ gives a simple detour of length $|E(P_i)| + 6$; by Lemma 1.3, $V(Q_i) \cap V(f) = \{\text{endpoints of } P_i\}$.
2. **Disjointness:** Since $B \cap C = \emptyset$ (none of the three types in $B$ belongs to $\mathfrak{S}_F$), Lemma 3.4(4) implies that $\operatorname{Chain}(b_1), \dots, \operatorname{Chain}(b_m)$ are pairwise vertex-disjoint and each is vertex-disjoint from every $c \in C$.
3. **Combining with Lemma 4.3:** By hypothesis $|C| \ge 2$, and by Lemma 3.4(3) (for $\mathfrak{S}_P$) or Lemma 3.4(2) (for $\mathfrak{S}_F$ with $k \in \{9, 10, 17, 18\}$), $C$ satisfies all hypotheses of Lemma 4.3. Let $\hat{C} = \{\hat{c} : c \in C\}$ be the pairwise vertex-disjoint sub-clusters constructed in the proof of Lemma 4.3, whose independent detours on $\partial f$ realize every extension in $[0, L]$. Because $Q_1, \dots, Q_m$ are pairwise vertex-disjoint and disjoint from $\bigcup_{\hat{c} \in \hat{C}} \hat{c}$ (and meet $\partial f$ only at the endpoints of $P_1, \dots, P_m$), simultaneously applying all $m$ detours $Q_1, \dots, Q_m$ together with the detours of $\hat{C}$ yields simple cycles in $G^\ast$ of every length in
$$\{|f| + 6m,\ |f| + 6m + 1,\ \dots,\ |f| + 6m + L\} \subseteq \Delta_{G^\ast}.$$

Since $|f| + 6m \le \alpha(|f|)$, if $L \ge \alpha(|f|) - |f| - 6m$ then $\alpha(|f|) \in \Delta_{G^\ast}$, giving a $2^r$-cycle ($r \le 7$) in $G^\ast \subseteq G$, contradicting $(\ast)$. Hence $L < \alpha(|f|) - |f| - 6m$. $\square$


*(Side note: in `erd_s_gy_rf_s_conjecture_for_cubic_planar_graphs.md` transcript, Eq. (15)–(17) drop the factor of $6$ in front of $\beta$, whereas Corollary 4.5 prints the correct $6 \cdot \beta$.)*

## 5. Discharging and Integer Programs
 
For $v \in V(G)$, let $\operatorname{ch}(v) = 4 - \deg(v)$ and for $f \in F(G)$ let $\operatorname{ch}(f) = 4 - |f|$.
 
**Lemma 5.1.**
$$\sum_{v \in V(G)} (4 - \deg(v)) + \sum_{f \in F(G)} (4 - |f|) = 8.$$
 
### Discharging Rules (1–15)
 
- **Rule (1).** If $f$ is an $(\ge 11, \ge 11, \ge 11)$-face or $(10, 10, \ge 10)$-face, then $f$ sends $\frac{1}{3}$ to each of the faces adjacent to it.
- **Rule (2).** If $f$ is a $(10, \ge 11, \ge 11)$-face, then $f$ sends $\frac{1}{5}$ to the 10-face adjacent to it, and $\frac{2}{5}$ to each $\ge 11$-face adjacent to it.
- **Rule (3).** If $f$ is a $(9, \ge 11, \ge 11)$-face, then $f$ sends $\frac{1}{2}$ to each $\ge 11$-face adjacent to it.
- **Rule (4).** Let $f$ be a $(5, \ge 10, \ge 10)$-face. Let $\Gamma(f) = \{f_1, f_2, f_3\}$ such that $|f_1| = 5$.
  - (a) If $f$ is the only 3-face adjacent to $f_1$, then $f$ sends $\frac{1}{2}$ to each $\ge 10$-face adjacent to it; otherwise
  - (b) $f_1$ is adjacent to a 3-face $g$ such that $g \ne f$. If $f_2$ and $g$ are disjoint then $f$ sends $\frac{5}{6}$ to $f_2$ and $\frac{1}{6}$ to $f_3$. If $f_3$ and $g$ are disjoint then $f$ sends $\frac{5}{6}$ to $f_3$ and $\frac{1}{6}$ to $f_2$.
- **Rule (5).** Let $f$ be a $(5, 9, \ge 11)$-face. Let $\Gamma(f) = \{f_1, f_2, f_3\}$ such that $|f_1| = 5$ and $|f_2| = 9$. Then,
  - (a) $f$ sends $\frac{1}{6}$ to $f_2$ and $\frac{5}{6}$ to $f_3$, unless
  - (b) there exists a 3-face $g \ne f$ such that $g$ is adjacent to $f_1$ and $f_2$, and then $f$ sends 1 to $f_3$.
- **Rule (6).** Let $f$ be a $(6, \ge 9, \ge 9)$-face.
  - (a) If $f$ is a $(6, 9, \ge 11)$-face, then $f$ sends $\frac{1}{6}$ to the adjacent 9-face, and $\frac{5}{6}$ to the adjacent $\ge 11$-face.
  - (b) If $f$ is a $(6, \ge 10, \ge 10)$-face, then $f$ sends $\frac{1}{2}$ to each adjacent $\ge 10$-face.
- **Rule (7).** Let $f$ be a $(6, 6, k)$-face such that $k \ge 9$. Let $\Gamma(f) = \{f_1, f_2, f_3\}$ such that $|f_1| = k$.
  - (a) If $k \ge 10$, then $f$ sends $\frac{4}{3}$ to $f_1$.
  - (b) If $k = 9$, then let $g$ be the face which is semi-adjacent to $f$ such that $v \in V(f)$, $u \in V(g)$, and $v$ is a $(3, 6, 6)$-vertex. Then, (i) $f$ sends $\frac{2}{3}$ to $f_1$ and (ii) if $|g| \ge 7$, then $f$ sends $\frac{2}{3}$ to $g$.
- **Rule (8).** A $(6, 6, 6)$-face sends 1 to each $\ge 9$ semi-adjacent face.
- **Rule (9).** A 5-face not adjacent to 3-faces but adjacent to at least two $\ge 7$-faces sends $\frac{1}{3}$ to each $\ge 7$-face adjacent to it.
- **Rule (10).** A $(\ge 10, 6, 6, 6, 6)$-face sends $\frac{2}{3}$ to the $\ge 10$-face adjacent to it.
- **Rule (11).** A $(6, 6, 6, 6, 6)$-face sends $\frac{1}{6}$ to each $\ge 10$ semi-adjacent face.
- **Rule (12).** A $(3, \ge 9, \ge 9)$-vertex sends $\frac{1}{2}$ to each incident $\ge 9$-face.
- **Rule (13).** A $(3, \ge 9, 6)$-vertex sends $\frac{1}{3}$ to the incident 6-face, and $\frac{2}{3}$ to the incident $\ge 9$-face.
- **Rule (14).** Let $v$ be a $(3, 5, \ge 9)$-vertex. Then,
  - (a) $v$ sends 1 to the incident $\ge 9$-face, unless
  - (b) the 5-face incident to $v$ is adjacent to two 3-faces, and every neighbour of $v$ is incident to a 3-face. In this case $v$ sends $\frac{2}{3}$ to the incident 9-face and $\frac{1}{3}$ to the incident 5-face.
- **Rule (15).** A vertex $v$ not sending charge by Rules (12–14), sends $\frac{1}{3}$ to each incident face.
*Remark 1.* If $f_1, f_2 \in F(G)$ are semi-adjacent faces via $vu \in E(G)$ and $f_1$ sends charge to $f_2$, the charge travels $f_1 \to v \to u \to f_2$. Hence charge enters a face only from $V(f) \cup E(f)$.
 
For every vertex $v \in V(G)$, $\operatorname{ch}^\ast(v) = 0$.
 
**5.2.** If $|f|\le 7$ then $ch^*(f)\le 0$.
 
*Proof.* Suppose $|f|=3$. Then $ch(f)=1$.
Let $\Gamma(f)=\{f_1,f_2,f_3\}$. We may assume that $f$ is adjacent to a $\le 9$-face, for otherwise by Rules (1, 2, 12), it is easily seen that $ch^*(f)=0$.
 
**Case 1.** Assume that $f$ is adjacent to a 9-face, say $f_1$. If $|f_2|, |f_3|\ge 9$ then by 2.2(1,2), $|f_2|,|f_3|\ge 11$, and $ch^*(f)=0$ by Rule(3, 12). Hence, by symmetry, assume that $|f_2|\le 7$. By 2.2(1) and 2.3(0), $5\le|f_2|\le 6$. If $|f_2|=5$ then by 2.2(1,2) and 2.3(0), $|f_3|\ge 11$. Thus $f$ is a $(5,9,\ge 11)$-face, and $ch^*(f)=0$ by Rule(5a, 5b, 14). If $|f_2|=6$, then as above, $|f_3|\ge 11$ or $|f_3|=6$. If $|f_3|\ge 11$, then $ch^*(f)=0$ by Rule(6a, 12, 13). If $|f_3|=6$, then by 2.11, $|g|\ge 7$ (where $g$ is as in Rule(7b)). By Rule(15), $f$ receives a charge of $\frac{1}{3}$ from the single $(3,6,6)$-vertex incident to it, and by Rule(7b), $f$ sends $\frac{2}{3}$ to each of $f_1$ and $g$. Hence, $ch^*(f)=0$.
 
**Case 2.** Suppose $f$ is not adjacent to a 9-face, but adjacent to a $\le 7$-face, say $f_1$. By 2.2(1), $5\le|f_1|\le 6$. If $|f_1|=5$, then, by 2.2(1) and as $f$ is not adjacent to a 9-face, $|f_2|,|f_3|\ge 10$, and by Rule(4, 12, 14), $ch^*(f)=0$. Hence, $|f_1|=6$, and thus for $i=2,3$, $|f_i|=6$ or $|f_i|\ge 10$. If $|f_2|\ne 6$ or $|f_3|\ne 6$ then $ch^*(f)=0$ by Rules (6b, 7a, 12, 13). Otherwise, $f$ is a $(6,6,6)$-face. By 2.7, $f$ has at least two semi-adjacent, say $g_1$ and $g_2$ such that $|g_1|,|g_2|\ge 9$. We then see that $ch^*(f)=0$ as by Rule (15), $f$ receives a charge of $\frac{1}{3}$ from each vertex incident to it, and by Rule(8), $f$ sends 1 to each of $g_1$ and $g_2$.
 
Suppose $|f|=5$. Then $ch(f)=-1$. Let $x_1,\ldots,x_5$ be the vertices of $f$ in a cyclic order. Let $\Gamma(f)=\{f_1,\ldots,f_5\}$ and assume that $E(f)\cap E(f_i)=x_ix_{i+1}$ (where $x_0:=x_5$ and $x_6:=x_1$). By our rules, $f$ receives no charge from semi-adjacent faces.
 
**Case 1.** Suppose that $f$ is not adjacent to a 3-face. Then $|f_i|\ge 6$, for $i=1,\ldots,5$. Let $\delta$ be the number of $\ge 7$ faces adjacent to $f$. If $\delta\ge 2$, then by Rules (9, 15), $ch^*(f)\le -1+5\cdot\frac{1}{3}-\delta\cdot\frac{1}{3}\le 0$. If $\delta=1$, say $|f_1|\ge 7$, then by 2.14, $|f_1|\ge 10$, and then by Rules (10, 15), $ch^*(f)\le -1+5\cdot\frac{1}{3}-\frac{2}{3}=0$. If $\delta=0$ (i.e., $f$ is a $(6,6,6,6,6)$-face), then by 2.15 each semi-adjacent face of $f$ is of length $\ge 10$. Hence, by Rules (11, 15), $ch^*(f)\le -1+5\cdot\frac{1}{3}-5\cdot\frac{1}{6}<0$.
 
**Case 2.** Suppose $f$ is adjacent to exactly one 3-face. By symmetry, assume that $|f_1|=3$. By 2.3, $|f_5|,|f_2|\ge 9$. Then $ch^*(f)=0$, as by Rule(14a) vertices in $V(f)\cap V(f_1)$ send no charge to $f$, and by Rule(15) every other vertex of $V(f)$ sends $\frac{1}{3}$ to $f$.
 
**Case 3.** Suppose $f$ is adjacent to two 3-faces. By symmetry and 2.3(1), assume that $|f_1|=|f_3|=3$. By Rule(14a), $x_4$ and $x_1$ send no charge to $f$. By Rule(14b) each of $x_2$ and $x_3$ sends $\frac{1}{3}$ to $f$. By Rule(15), $x_5$ sends $\frac{1}{3}$ to $f$. Hence, $ch^*(f)=0$.
 
Suppose $|f|=6$. Then $ch(f)=-2$. By our Rules, $f$ only receives charge according to Rules(13, 15), and then $ch^*(f)=-2+6\cdot\frac{1}{3}=0$.
 
Suppose $|f|=7$. $ch(f)=-3$. Let $\delta$ be the number of 5-faces adjacent to $f$. By 2.2(1) and 2.3(2), $\delta\le 2$.
 
**Case 1.** Suppose $f$ receives charge from a semi-adjacent face, say $f'$. If this is the case, then Rule(7b) was applied. By this rule, there is a cluster $c$ of $f$ of type $(6^{\underline{3}}6)$ such that $|f'|=3$ and $f'\in F(c)$. By this rule, $f'$ sends $\frac{2}{3}$ to $f$. By 2.11 and 2.3(0), we see that $\delta=0$ and $f'$ is the sole semi-adjacent face sending charge to $f$. Hence, by Rules (7b, 15), $ch^*(f)=-3+7\cdot\frac{1}{3}+\frac{2}{3}=0$.
 
**Case 2.** Suppose $f$ receives no charge from a semi-adjacent face. If $\delta=0$, then $f$ only receives charge by Rule(15), and $ch^*(f)=-3+7\cdot\frac{1}{3}<0$. If $\delta\ge 1$ then let $g$ be a 5-face adjacent to $f$. We see that $g$ sends to $f$ a charge of at most $\frac{1}{3}$. Indeed, if $g$ is adjacent to a 3-face, then by our rules $g$ sends no charge to $f$. If $g$ is not adjacent to a 3-face, then by 2.14, we conclude that $g$ is adjacent to at least two $\ge 7$-faces, and then by Rule(9), $g$ sends $\frac{1}{3}$ to $f$. As $\delta\le 2$ then by Rules (9, 15), $ch^*(f)\le -3+7\cdot\frac{1}{3}+2\cdot\frac{1}{3}=0$. $\Box$
 
**5.3.** Under Hypothesis A,
1. Let $g\in\Gamma(f)$. If $g$ sends charge to $f$, then there is $c\in\Pi_f$ with $g\in F(c)$.
2. Let $v\in V(f)$. If $v$ sends charge to $f$ which is strictly larger than $\frac{1}{3}$, then there is $c\in\Pi_f$ with $v\in V(P(c))$.
3. Suppose $c\in\Pi_f$ and let $v$ be an endpoint of $P(c)$. Let $g\in F(c)$ so that $v\in V(g)$. If $|g|\ge 6$, then $v$ sends $\frac{1}{3}$ to $f$.
*Proof.* (1) By Remark 1 and Rules (1–15), if $g$ sends charge to $f$, then $|g|\in\{3,5\}$ and $g$ is adjacent to $f$. Thus, $c:=g$ is a cluster of $f$ of type $(|g|)$. By definition of $\Pi_f$, there is a cluster $c'$ of $f$ so that $c\subseteq c'$ (possibly $c=c'$) and $g\in \text{Chain}(c')$, as required.
 
**(2)** By Rules(1–15), if $v$ sends to $f$ a charge which is strictly larger than $\frac{1}{3}$ then there is a face $g\in F(G)$ so that either $|g|=3$, $g$ and $f$ are adjacent and $v\in V(g)\cap V(f)$ or $|g|\in\{3,5\}$, $g$ and $f$ are semi-adjacent, and the charge of $g$ is sent to $f$ via $v$. We may assume that the latter case holds, as the former follows as in (1). By Rules (7, 8, 11), $g$ is contained in a cluster of $f$ of type $(6^{\underline{3}}6)$, $(6^{\frac{9}{3}}6)$ or $(6^{656}6)$ and the proof follows by definition of $\Pi_f$.
 
**(3)** Let $g_1$ be the face incident to $v$, other than $f$ and $g$. By 3.4(1), $g_1\notin F(c')$ for every $c'\in\Pi_f$ distinct from $c$. In particular, as $\{(3),(5)\}\in\mathfrak{S}_{all}$, $|g_1|\ge 6$. If there exists $g_2\in F(c)$ so that $g_2$ is semi-adjacent to $f$ and $g_2$ sends charge to $f$ via $v$, then $v$ is not an endpoint of $P(c)$. Hence, $v$ is a $(\ge 6,\ge 9,\ge 6)$-vertex which is not a link between $f$ and a semi-adjacent face of $f$ which sends charge to $f$. Hence, Rule (15) is applied to $v$. $\Box$
 
**Lemma 5.4.** Under Hypothesis A, let $c \in \Pi_f$.

1. Suppose $t(c) = (3)$. Let $F(c) = \{f_1\}$.
   * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = 1$ and $\operatorname{fr}_f(c) = \frac{1}{2}$.
   * **(b)** Suppose $|f| \ge 11$.
     * **i.** If $f_1$ is adjacent to a $9$-face, then $\operatorname{ch}_f(c) = \frac{3}{2}$ and $\operatorname{fr}_f(c) = \frac{3}{4}$.
     * **ii.** If $f_1$ is adjacent to exactly one $10$-face, then $\operatorname{ch}_f(c) = \frac{7}{5}$ and $\operatorname{fr}_f(c) = \frac{7}{10}$.
     * **iii.** If $f_1$ is adjacent to two $10$-faces, then $\operatorname{ch}_f(c) = \frac{4}{3}$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
   * **(c)** If $|f| = 10$, then $\operatorname{ch}_f(c) = \frac{6}{5}$ and $\operatorname{fr}_f(c) = \frac{3}{5}$, unless $f_1$ is adjacent to at least two $10$-faces, and then $\operatorname{ch}_f(c) = \frac{4}{3}$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
2. If $t(c) = (5)$, then $\operatorname{ch}_f(c) = 1$ and $\operatorname{fr}_f(c) = \frac{1}{2}$.
3. Suppose $t(c) = (3, 5)$. Let $F(c) = \{f_1, f_2\}$ such that $|f_1| = 3$ and $|f_2| = 5$.
   * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = 2$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
   * **(b)** If $|f| \ge 10$, then $\operatorname{ch}_f(c) = \frac{7}{3}$ and $\operatorname{fr}_f(c) = \frac{7}{9}$, unless $f_1$ is adjacent to a $9$-face, and then $\operatorname{ch}_f(c) = \frac{8}{3}$ and $\operatorname{fr}_f(c) = \frac{8}{9}$.
4. Suppose $t(c) = (3, 5, 3)$.
   * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = \frac{7}{3}$ and $\operatorname{fr}_f(c) = \frac{7}{12}$.
   * **(b)** If $|f| \ge 10$, then $\operatorname{ch}_f(c) = \frac{8}{3}$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
5. Suppose $t(c) = (3, 5^3)$.
   * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = 2$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
   * **(b)** If $|f| \ge 10$, then $\operatorname{ch}_f(c) = \frac{8}{3}$ and $\operatorname{fr}_f(c) = \frac{8}{9}$.
6. Suppose $t(c) = (3, 6)$.
   * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = \frac{5}{3}$ and $\operatorname{fr}_f(c) = \frac{5}{9}$.
   * **(b)** If $|f| \ge 10$, then $\operatorname{ch}_f(c) = 2$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
7. Suppose $t(c) = (3, 6, 5)$.
   * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = \frac{7}{3}$ and $\operatorname{fr}_f(c) = \frac{7}{12}$.
   * **(b)** If $|f| \ge 10$, then $\operatorname{ch}_f(c) = \frac{8}{3}$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
8. Suppose $t(c) = (6, 3, 6)$.
   * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = \frac{8}{3}$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
   * **(b)** If $|f| \ge 10$, then $\operatorname{ch}_f(c) = \frac{10}{3}$ and $\operatorname{fr}_f(c) = \frac{5}{6}$.
9. If $t(c) = (6, 3, 6, 5)$, then $\operatorname{ch}_f(c) = 4$ and $\operatorname{fr}_f(c) = \frac{4}{5}$.
10. Suppose $t(c) = (3, 5, 6, 3)$.
    * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = \frac{10}{3}$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
    * **(b)** If $|f| \ge 10$, then $\operatorname{ch}_f(c) = 4$ and $\operatorname{fr}_f(c) = \frac{4}{5}$.
11. If $t(c) = (6, 3, 6, 6, 3)$, then $\operatorname{ch}_f(c) = 5$ and $\operatorname{fr}_f(c) = \frac{5}{6}$.
12. If $t(c) = (3, 6, 6, 3, 6, 6, 3)$, then $\operatorname{ch}_f(c) = \frac{20}{3}$ and $\operatorname{fr}_f(c) = \frac{5}{6}$.
13. Suppose $t(c) = (3, 6, 6, 3)$.
    * **(a)** If $|f| = 9$, then $\operatorname{ch}_f(c) = 3$ and $\operatorname{fr}_f(c) = \frac{3}{5}$.
    * **(b)** If $|f| \ge 10$, then $\operatorname{ch}_f(c) = \frac{11}{3}$ and $\operatorname{fr}_f(c) = \frac{11}{15}$.
14. If $t(c) = (6, 3, 6, 5, 3)$, then $\operatorname{ch}_f(c) = \frac{16}{3}$ and $\operatorname{fr}_f(c) = \frac{8}{9}$.
15. If $t(c) = (6^{\underline{3}}6)$, then $\operatorname{ch}_f(c) = 2$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
16. If $t(c) = (6^{\underline{9}}6)$, then $\operatorname{ch}_f(c) = \frac{5}{3}$ and $\operatorname{fr}_f(c) = \frac{5}{9}$.
17. If $t(c) = (6^{\underline{3}}6, 5)$, then $\operatorname{ch}_f(c) = \frac{8}{3}$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
18. If $t(c) = (6^{\underline{3}}6, 5, 3)$, then $\operatorname{ch}_f(c) = 4$ and $\operatorname{fr}_f(c) = \frac{4}{5}$.
19. If $t(c) = (6^{\underline{3}}6, 6, 3)$, then $\operatorname{ch}_f(c) = \frac{11}{3}$ and $\operatorname{fr}_f(c) = \frac{11}{15}$.
20. If $t(c) = (6^{656}6)$, then $\operatorname{ch}_f(c) = \frac{7}{6}$ and $\operatorname{fr}_f(c) = \frac{7}{18}$.
21. If $t(c) = (6^6 5^6 6)$, then $\operatorname{ch}_f(c) = 2$ and $\operatorname{fr}_f(c) = \frac{1}{2}$.
22. If $t(c) = (9, 3, 5, 3)$, then $\operatorname{ch}_f(c) = \frac{11}{3}$ and $\operatorname{fr}_f(c) = \frac{11}{15}$.
23. If $t(c) = (3, 9, 3, 5, 3)$, then $\operatorname{ch}_f(c) = \frac{29}{6}$ and $\operatorname{fr}_f(c) = \frac{29}{36}$.
24. If $t(c) = (3, 9, 3, 5)$, then $\operatorname{ch}_f(c) = \frac{25}{6}$ and $\operatorname{fr}_f(c) = \frac{5}{6}$.
25. If $t(c) = (5, 3, 9, 3, 5)$, then $\operatorname{ch}_f(c) = \frac{16}{3}$ and $\operatorname{fr}_f(c) = \frac{8}{9}$.
26. If $t(c) = (9, 3, 5^3)$, then $\operatorname{ch}_f(c) = \frac{19}{6}$ and $\operatorname{fr}_f(c) = \frac{19}{24}$.
27. If $t(c) = (3, 9, 3, 5^3)$, then $\operatorname{ch}_f(c) = \frac{13}{3}$ and $\operatorname{fr}_f(c) = \frac{13}{15}$.
28. If $t(c) = (5, 9, 3, 5^3)$, then $\operatorname{ch}_f(c) = \frac{23}{6}$ and $\operatorname{fr}_f(c) = \frac{23}{30}$.
29. If $t(c) = (5, 3, 9, 3, 5^3)$, then $\operatorname{ch}_f(c) = \frac{11}{2}$ and $\operatorname{fr}_f(c) = \frac{11}{12}$.
30. If $t(c) = (5^3, 3, 9, 3, 5^3)$, then $\operatorname{ch}_f(c) = \frac{17}{3}$ and $\operatorname{fr}_f(c) = \frac{17}{18}$.
31. If $t(c) = (9, 5^3, 3)$, then $\operatorname{ch}_f(c) = 3$ and $\operatorname{fr}_f(c) = \frac{3}{4}$.
32. If $t(c) = (3, 9, 5^3, 3)$, then $\operatorname{ch}_f(c) = \frac{25}{6}$ and $\operatorname{fr}_f(c) = \frac{5}{6}$.
33. If $t(c) = (9, 3, 6)$, then $\operatorname{ch}_f(c) = \frac{8}{3}$ and $\operatorname{fr}_f(c) = \frac{2}{3}$.
34. If $t(c) = (3, 9, 3, 6)$, then $\operatorname{ch}_f(c) = \frac{23}{6}$ and $\operatorname{fr}_f(c) = \frac{23}{30}$.
35. If $t(c) = (3, 6, 5, 6, 3)$, then $\operatorname{ch}_f(c) = \frac{13}{3}$ and $\operatorname{fr}_f(c) = \frac{13}{18}$.
36. If $t(c) = (5^3, 3, 9, 5, 9, 3, 5^3)$, then $\operatorname{ch}_f(c) = \frac{20}{3}$ and $\operatorname{fr}_f(c) = \frac{5}{6}$.

*Proof.* As the proof is merely a routine checking, we only prove item (1). Items (2)–(36) are proved in a similar way.
 
**(1)** is proved as follows. First note that by the definition of $\Pi_f$, every face adjacent to $f_1$ is of length at least 9. If $|f| = 9$, then by 2.2, any face adjacent to $f_1$, other than $f$, is of length $\ge 11$, and (a) follows by Rules (3,12). Suppose $|f| \ge 11$ (the proof when $|f| = 10$ follows by the same arguments). If $f_1$ is adjacent to a 9-face, then by 2.2, the third face adjacent to $f_1$ is of $\text{size} \ge 11$, and the claim follows by Rules (3,12). If $f_1$ is adjacent to exactly one 10-face, then by 2.2, $f_1$ is not adjacent to a 9-face. Thus the third face adjacent to $f_1$ is of length $\ge 11$ and the claim follows by Rules (2,12). If $f_1$ is adjacent to two 10-faces, then the claim follows by Rules (2,12).

**Lemma 5.4a (External neighbor bounds for $c \in \Pi_f$).** Under Hypothesis A, let $c \in \Pi_f$ and let $g \in \operatorname{Chain}(c)$ share an endpoint $v$ of $P(c)$ with an external face $h \in \Gamma_G(f) \setminus F(c)$ (so $v \in V(g) \cap V(h) \cap V(f)$).
1. **If $|g| \ge 6$:** $|h| \ge 6$, and $v$ sends $\frac{1}{3}$ to $f$ by Lemma 5.3(3).
2. **If $|g| = 5$:** $|h| \ge 6$ (else $h \cup c$ contradicts $\Pi_f$-maximality or Corollary 2.3(2)), so $v$ sends $\frac{1}{3}$ to $f$ by Rule 15. Moreover, if $g$ is not adjacent to a $3$-face in $F(c)$, then $g$ is not adjacent to any $3$-face in $G$ (else $c$ enlarges in $\Upsilon_f$); and if $t(c) \ne (6^6 5^6 6)$, $g$ is adjacent to at least two $\ge 7$-faces (else $g$ is a $(\ge 10, 6, 6, 6, 6)$-face by Lemma 2.14, forming $(6^6 5^6 6)$ or contradicting Corollary 3.3), so $g$ sends $\frac{1}{3}$ to $f$ by Rule 9.
3. **If $|g| = 3$:** $|h| \ge 9$ (Corollary 2.3(1), Lemma 2.2(1) for $7$, and $\Pi_f$-maximality for $5, 6$). Furthermore:
   * If $|f| = 9$, then $|h| \ge 11$ (Lemma 2.2(1,2) and Corollary 2.3(5)).
   * If $t(c) \notin \{(3), (3,5)\}$, then $|h| \ge 10$ (otherwise $|h| = 9$ and $h \cup c$ contains a larger cluster in $\mathfrak{S}_{\text{all}}$ — e.g. $(9,3,5,3), (9,3,5^3), (9,3,6)$ — or violates Lemma 2.2(1) / Corollary 2.3(0), contradicting $c \in \Pi_f$).

*Proof.* Immediate from Lemma 5.3(3), Lemmas 2.2–2.3, Lemma 2.14, and the maximality of $c \in \Pi_f$ against $\mathfrak{S}_{\text{all}}$. $\square$
---
```python
#!/usr/bin/env python3
"""
File: verify_lemma_5_4.py
Exact verification of Heckman-Krakovski Lemma 5.4 (items 1-36)
directly from Discharging Rules (1)-(15) and Lemma 5.4a.
Output: ALL 50 Lemma 5.4 cases verified exactly.
"""
from fractions import Fraction


def vertex_charge_to_f(s1, s2, f_size, five_has_two_3=False, all_nbrs_touch_3=False):
    """Rules (12)-(15): charge sent to f by a vertex incident to (f, s1, s2)."""
    a, b = sorted((s1, s2))
    if a == 3:
        if b >= 9:
            return Fraction(1, 2)  # Rule 12
        if b == 6:
            return Fraction(2, 3)  # Rule 13
        if b == 5:
            return Fraction(2, 3) if (five_has_two_3 and all_nbrs_touch_3) else Fraction(1, 1)  # Rule 14
    return Fraction(1, 3)  # Rule 15


def tri_charge_to_f(f_size, s1, s2, five_two_3=False, other_3_touches_f=False, other_3_touches_9=False):
    """Rules (1)-(7): charge sent to f by an adjacent 3-face with other neighbors (s1, s2)."""
    a, b = sorted((s1, s2))
    if a >= 10 and b >= 10:
        n10 = sum(x == 10 for x in (f_size, a, b))
        if f_size >= 11:
            return Fraction(2, 5) if n10 == 1 else Fraction(1, 3)  # Rules 1, 2
        if f_size == 10:
            return Fraction(1, 5) if n10 == 1 else Fraction(1, 3)  # Rules 1, 2
        return Fraction(0, 1)  # Rule 3 (f_size == 9)
    if a == 9 and b >= 11:
        return Fraction(1, 2) if f_size >= 11 else Fraction(0, 1)  # Rule 3
    if a == 5:
        if f_size == 9:
            return Fraction(0, 1) if (five_two_3 and other_3_touches_f) else Fraction(1, 6)  # Rule 5
        if b == 9:
            return Fraction(1, 1) if (five_two_3 and other_3_touches_9) else Fraction(5, 6)  # Rule 5
        # (5, >=10, >=10)
        if not five_two_3:
            return Fraction(1, 2)  # Rule 4a
        return Fraction(1, 6) if other_3_touches_f else Fraction(5, 6)  # Rule 4b
    if a == 6 and b == 6:
        return Fraction(4, 3) if f_size >= 10 else Fraction(2, 3)  # Rule 7a, 7b(i)
    if a == 6 and b >= 9:
        if f_size == 9:
            return Fraction(1, 6)  # Rule 6a
        return Fraction(5, 6) if b == 9 else Fraction(1, 2)  # Rule 6a, 6b
    raise ValueError(f"Unhandled 3-face neighbors: {(f_size, a, b)}")


def eval_cluster(chain, f_size, ext_left=11, ext_right=11, ears=(), bridge=None):
    """
    chain: list of face sizes along P(c), e.g. [9, 3, 5]
    ears:  indices i in chain where chain[i]==5 has a 5^3 ear (3-face off f)
    bridge: None, '3_6' (Rule 8), '3_9' (Rule 7b.ii), '5_6' (Rule 11), or '5_10' (Rule 10 on chain 5)
    """
    n = len(chain)
    ear_set = set(ears)
    total = Fraction(0, 1)

    # Helper: does chain[i] (a 5-face) have 2 adjacent 3-faces?
    def five_two_3(i):
        cnt = (i in ear_set) + (i > 0 and chain[i - 1] == 3) + (i + 1 < n and chain[i + 1] == 3)
        return cnt >= 2

    # 1. Vertex charges along P(c): n+1 vertices
    for k in range(n + 1):
        left = ext_left if k == 0 else chain[k - 1]
        right = ext_right if k == n else chain[k]
        two3 = all3 = False
        if (left == 3 and right == 5) or (left == 5 and right == 3):
            fi = k if right == 5 else k - 1
            two3 = five_two_3(fi)
            # In a (3,5,3) chain, both neighbors of v on f touch a 3-face; with a 5^3 ear, the outer vertex does not.
            all3 = (fi > 0 and chain[fi - 1] == 3) and (fi + 1 < n and chain[fi + 1] == 3)
        total += vertex_charge_to_f(left, right, f_size, two3, all3)

    # 2. Adjacent face charges along P(c)
    for i, s in enumerate(chain):
        left = ext_left if i == 0 else chain[i - 1]
        right = ext_right if i == n - 1 else chain[i + 1]
        if s == 3:
            two3 = o_f = o_9 = False
            if left == 5 or right == 5:
                fi = i - 1 if left == 5 else i + 1
                two3 = five_two_3(fi)
                if two3:
                    if fi in ear_set:
                        # Ear is disjoint from f; it touches a 9-face iff the 3-face is between 9 and 5^3
                        o_f = False
                        o_9 = (left == 9 or right == 9)
                    else:
                        # Other 3-face is on f
                        o_f = True
                        o_9 = False
            total += tri_charge_to_f(f_size, left, right, two3, o_f, o_9)
        elif s == 5:
            has3 = (i in ear_set) or (left == 3) or (right == 3)
            if not has3:
                total += Fraction(2, 3) if bridge == "5_10" else Fraction(1, 3)  # Rules 10, 9

    # 3. Semi-adjacent bridge charges
    if bridge == "3_6":
        total += Fraction(1, 1)      # Rule 8
    elif bridge == "3_9":
        total += Fraction(2, 3)      # Rule 7b(ii)
    elif bridge == "5_6":
        total += Fraction(1, 6)      # Rule 11

    return total, total / (n + 1)


# (label, kwargs, expected ch_f, expected fr_f)
CASES = [
    ("1a: (3) |f|=9",                dict(chain=[3], f_size=9,  ext_left=11, ext_right=11), Fraction(1, 1),   Fraction(1, 2)),
    ("1b.i: (3) |f|>=11, 9-nbr",     dict(chain=[3], f_size=11, ext_left=9,  ext_right=11), Fraction(3, 2),   Fraction(3, 4)),
    ("1b.ii: (3) |f|>=11, one 10",   dict(chain=[3], f_size=11, ext_left=10, ext_right=11), Fraction(7, 5),   Fraction(7, 10)),
    ("1b.iii: (3) |f|>=11, two 10s", dict(chain=[3], f_size=11, ext_left=10, ext_right=10), Fraction(4, 3),   Fraction(2, 3)),
    ("1c: (3) |f|=10, no 10-nbr",    dict(chain=[3], f_size=10, ext_left=11, ext_right=11), Fraction(6, 5),   Fraction(3, 5)),
    ("1c: (3) |f|=10, >=1 10-nbr",   dict(chain=[3], f_size=10, ext_left=10, ext_right=11), Fraction(4, 3),   Fraction(2, 3)),
    ("2: (5)",                       dict(chain=[5], f_size=11),                            Fraction(1, 1),   Fraction(1, 2)),
    ("3a: (3,5) |f|=9",              dict(chain=[3,5], f_size=9),                           Fraction(2, 1),   Fraction(2, 3)),
    ("3b: (3,5) |f|>=10, no 9",      dict(chain=[3,5], f_size=11, ext_left=10),             Fraction(7, 3),   Fraction(7, 9)),
    ("3b: (3,5) |f|>=11, 9-nbr",     dict(chain=[3,5], f_size=11, ext_left=9),              Fraction(8, 3),   Fraction(8, 9)),
    ("4a: (3,5,3) |f|=9",            dict(chain=[3,5,3], f_size=9),                         Fraction(7, 3),   Fraction(7, 12)),
    ("4b: (3,5,3) |f|>=10",          dict(chain=[3,5,3], f_size=11),                        Fraction(8, 3),   Fraction(2, 3)),
    ("5a: (3,5^3) |f|=9",            dict(chain=[3,5], f_size=9,  ears=(1,)),               Fraction(2, 1),   Fraction(2, 3)),
    ("5b: (3,5^3) |f|>=10",          dict(chain=[3,5], f_size=11, ears=(1,)),               Fraction(8, 3),   Fraction(8, 9)),
    ("6a: (3,6) |f|=9",              dict(chain=[3,6], f_size=9),                           Fraction(5, 3),   Fraction(5, 9)),
    ("6b: (3,6) |f|>=10",            dict(chain=[3,6], f_size=11),                          Fraction(2, 1),   Fraction(2, 3)),
    ("7a: (3,6,5) |f|=9",            dict(chain=[3,6,5], f_size=9),                         Fraction(7, 3),   Fraction(7, 12)),
    ("7b: (3,6,5) |f|>=10",          dict(chain=[3,6,5], f_size=11),                        Fraction(8, 3),   Fraction(2, 3)),
    ("8a: (6,3,6) |f|=9",            dict(chain=[6,3,6], f_size=9),                         Fraction(8, 3),   Fraction(2, 3)),
    ("8b: (6,3,6) |f|>=10",          dict(chain=[6,3,6], f_size=11),                        Fraction(10, 3),  Fraction(5, 6)),
    ("9: (6,3,6,5)",                 dict(chain=[6,3,6,5], f_size=11),                      Fraction(4, 1),   Fraction(4, 5)),
    ("10a: (3,5,6,3) |f|=9",         dict(chain=[3,5,6,3], f_size=9),                       Fraction(10, 3),  Fraction(2, 3)),
    ("10b: (3,5,6,3) |f|>=10",       dict(chain=[3,5,6,3], f_size=11),                      Fraction(4, 1),   Fraction(4, 5)),
    ("11: (6,3,6,6,3)",              dict(chain=[6,3,6,6,3], f_size=11),                    Fraction(5, 1),   Fraction(5, 6)),
    ("12: (3,6,6,3,6,6,3)",          dict(chain=[3,6,6,3,6,6,3], f_size=11),                Fraction(20, 3),  Fraction(5, 6)),
    ("13a: (3,6,6,3) |f|=9",         dict(chain=[3,6,6,3], f_size=9),                       Fraction(3, 1),   Fraction(3, 5)),
    ("13b: (3,6,6,3) |f|>=10",       dict(chain=[3,6,6,3], f_size=11),                      Fraction(11, 3),  Fraction(11, 15)),
    ("14: (6,3,6,5,3)",              dict(chain=[6,3,6,5,3], f_size=11),                    Fraction(16, 3),  Fraction(8, 9)),
    ("15: (6^_3_6)",                 dict(chain=[6,6], f_size=11, bridge="3_6"),            Fraction(2, 1),   Fraction(2, 3)),
    ("16: (6^_9_6)",                 dict(chain=[6,6], f_size=11, bridge="3_9"),            Fraction(5, 3),   Fraction(5, 9)),
    ("17: (6^_3_6,5)",               dict(chain=[6,6,5], f_size=11, bridge="3_6"),          Fraction(8, 3),   Fraction(2, 3)),
    ("18: (6^_3_6,5,3)",             dict(chain=[6,6,5,3], f_size=11, bridge="3_6"),        Fraction(4, 1),   Fraction(4, 5)),
    ("19: (6^_3_6,6,3)",             dict(chain=[6,6,6,3], f_size=11, bridge="3_6"),        Fraction(11, 3),  Fraction(11, 15)),
    ("20: (6^{656}6)",               dict(chain=[6,6], f_size=11, bridge="5_6"),            Fraction(7, 6),   Fraction(7, 18)),
    ("21: (6^6 5^6 6)",              dict(chain=[6,5,6], f_size=11, bridge="5_10"),         Fraction(2, 1),   Fraction(1, 2)),
    ("22: (9,3,5,3)",                dict(chain=[9,3,5,3], f_size=11),                      Fraction(11, 3),  Fraction(11, 15)),
    ("23: (3,9,3,5,3)",              dict(chain=[3,9,3,5,3], f_size=11),                    Fraction(29, 6),  Fraction(29, 36)),
    ("24: (3,9,3,5)",                dict(chain=[3,9,3,5], f_size=11),                      Fraction(25, 6),  Fraction(5, 6)),
    ("25: (5,3,9,3,5)",              dict(chain=[5,3,9,3,5], f_size=11),                    Fraction(16, 3),  Fraction(8, 9)),
    ("26: (9,3,5^3)",                dict(chain=[9,3,5], f_size=11, ears=(2,)),             Fraction(19, 6),  Fraction(19, 24)),
    ("27: (3,9,3,5^3)",              dict(chain=[3,9,3,5], f_size=11, ears=(3,)),           Fraction(13, 3),  Fraction(13, 15)),
    ("28: (5,9,3,5^3)",              dict(chain=[5,9,3,5], f_size=11, ears=(3,)),           Fraction(23, 6),  Fraction(23, 30)),
    ("29: (5,3,9,3,5^3)",            dict(chain=[5,3,9,3,5], f_size=11, ears=(4,)),         Fraction(11, 2),  Fraction(11, 12)),
    ("30: (5^3,3,9,3,5^3)",          dict(chain=[5,3,9,3,5], f_size=11, ears=(0, 4)),       Fraction(17, 3),  Fraction(17, 18)),
    ("31: (9,5^3,3)",                dict(chain=[9,5,3], f_size=11, ears=(1,)),             Fraction(3, 1),   Fraction(3, 4)),
    ("32: (3,9,5^3,3)",              dict(chain=[3,9,5,3], f_size=11, ears=(2,)),           Fraction(25, 6),  Fraction(5, 6)),
    ("33: (9,3,6)",                  dict(chain=[9,3,6], f_size=11),                        Fraction(8, 3),   Fraction(2, 3)),
    ("34: (3,9,3,6)",                dict(chain=[3,9,3,6], f_size=11),                      Fraction(23, 6),  Fraction(23, 30)),
    ("35: (3,6,5,6,3)",              dict(chain=[3,6,5,6,3], f_size=11),                    Fraction(13, 3),  Fraction(13, 18)),
    ("36: (5^3,3,9,5,9,3,5^3)",      dict(chain=[5,3,9,5,9,3,5], f_size=11, ears=(0, 6)),   Fraction(20, 3),  Fraction(5, 6)),
]

if __name__ == "__main__":
    for label, kw, exp_ch, exp_fr in CASES:
        ch, fr = eval_cluster(**kw)
        assert ch == exp_ch and fr == exp_fr, f"FAIL {label}: got ({ch}, {fr}), expected ({exp_ch}, {exp_fr})"
    print(f"ALL {len(CASES)} Lemma 5.4 cases verified exactly.")
```     
---
 
**5.5.** If $|f| \ge 72$, then $ch^*(f) \le 0$.
 
*Proof.* Let $v \in V(f)$. If $v \in V(P(c))$ for some $c \in \Pi_f$, then by (10), $v$ sends a charge of $fr_f(c)$ to $f$. Otherwise, by (5), $v$ sends $\frac{1}{3}$ to $f$. Hence $v$ sends a charge of at most $\mu$ to $f$, where $\mu = \max\{\frac{1}{3}, \max_{c \in \Pi_f}\{fr_f(c)\}\}$. By 5.4, $\mu \le \frac{17}{18}$. Hence, $ch^*(f) \le (4 - k) + \frac{17}{18}k$ and for $k \ge 72$, $ch^*(f) \le 0$.
 
---
 
**5.6.** If $9 \le |f| \le 15$, then $ch^*(f) \le 0$.
 
*Proof.* Suppose $|f| = 15$. By 2.2(1), if $c \in \Pi_f$ and $|S_{t(c)}| > 0$, then $F(c)$ contains no 3-face adjacent to $f$. Hence by inspection of $\mathfrak{S}_{all}$,
$$t(c) \in \{(5), (6^{\underline{3}}6), (6^{\underline{3}}6,5), \left(6^{\overset{6}{656}}6\right), (6^65^66), (6^{\frac{9}{3}}6)\}$$
By 5.4, $fr_f(c) \le \frac{2}{3}$. By (9), $ch^*(f) \le 4 - |f| + \frac{2}{3} \cdot |f| = 4 - 15 + \frac{2}{3} \cdot 15 < 0$.
 
Suppose $|f| = 14$. If $c \in \Pi_f$, then $c$ does not extend $f$ by two. By 4.1,
$$t(c) \in T := \{(3), (5), (3,6), (6,3,6), (3,6,5), (6,3,6,5), (6^{\underline{3}}6,6,3), (6^{\underline{3}}6), (6^{\underline{3}}6,5), (6^{656}6), (6^65^66), (6^{\frac{9}{3}}6), (9,3,6)\}$$
Let $T' := \{(3), (6,3,6), (6^{\underline{3}}6,6,3), (6,3,6,5)\} \subseteq T$. By 5.4, $fr_f(c) \le \frac{2}{3}$ for every $c \in T \setminus T'$. We may assume that $\sum_{X \in T'} |S_X| \ge 1$; for otherwise $ch^*(f) \le 4 - |f| + |f| \cdot \frac{2}{3} \le 4 - 14 + 14 \cdot \frac{2}{3} < 0$. By 2.3(1), 3.4(1), and 2.2(1), we deduce that $\sum_{X \in T'} |S_X| = 1$. Let $X \in T'$ so that $|S_X| = 1$ and let $c \in S_X$. Then, by (9), $ch^*(f) \le 4 - |f| + |P(c)| \cdot fr_f(c) + (|f| - |P(c)|) \cdot \frac{2}{3}$. If $X = (6,3,6)$, then by 5.4(8), $fr_f(c) \le \frac{5}{6}$ and $|P(c)| = 4$; hence $ch^*(f) \le 4 - 14 + 4 \cdot \frac{5}{6} + 10 \cdot \frac{2}{3} = 0$. If $X \in T' \setminus \{(6,3,6)\}$, then $|P(c)| \le 5$ and by 5.4(1,9,19), $fr_f(c) \le \frac{4}{5}$; hence, $ch^*(f) \le 4 - 14 + 5 \cdot \frac{4}{5} + 9 \cdot \frac{2}{3} = 0$.
 
Suppose $|f| = 13$. By 2.3(0), $f$ is not adjacent to a 5-face, and $c$ does not extend $f$ by three, for every $c \in \Pi_f$. Hence using 4.1 we see that $t(c) \in \{(3), (6^{\underline{3}}6), (6^{656}6), (6^{\frac{9}{3}}6)\}$. By 5.4, we see that if $t(c) \in \{(6^{\underline{3}}6), (6^{656}6), (6^{\frac{9}{3}}6)\}$, then $|P(c)| = 3$ and $fr_f(c) \le \frac{2}{3}$; and if $t(c) = (3)$, then $|P(c)| = 2$ and $fr_f(c) \le \frac{3}{4}$. By 4.5(2), $|S_{(3)}| \le 2$. Hence, $ch^*(f) \le 4 - |f| + 4 \cdot \frac{3}{4} + (|f| - 4) \cdot \frac{2}{3} = 4 - 13 + 4 \cdot \frac{3}{4} + (13 - 4) \cdot \frac{2}{3} = 0$.
 
Suppose $|f| = 12$. By 2.3(0), $f$ is not adjacent to a six face, and $c$ does not extend $f$ by four, for every $c \in \Pi_f$. By 4.1, $t(c) \in T := \{(3), (5), (3,5), (3,5,3)\}$. By 3.4(1) and 2.3(1,2) we see that:
 
**(i)** for distinct $c_1, c_2 \in \Pi_f$, $c_1$ and $c_2$ are disjoint.
 
By 4.5(1),
 
**(ii)** $3 \cdot |S_{(3,5,3)}| + |S_{(3)}| + 3 \cdot |S_{(3,5)}| < 4$.
 
By (i) and 2.2(1),
 
**(iii)** if $|S_{(3,5,3)}| + |S_{(3)}| + |S_{(3,5)}| \ge 1$, then $|S_{(5)}| = 0$.
 
We may assume that the following holds:
 
- **(a)** $|S_{(3,5,3)}| = 0$. For otherwise, let $c \in S_{(3,5,3)}$. Note that $|P(c)| = 4$. By 5.4(4b), $fr_f(c) = \frac{2}{3}$. Hence, by (i) and (ii), $ch^*(f) \le 4 - 12 + 4 \cdot \frac{2}{3} + (12 - 4) \cdot \frac{1}{3} < 0$.
- **(b)** $|S_{(3,5)}| = 0$. For otherwise let $c \in S_{(3,5)}$. Note that $|P(c)| = 3$. By (i)–(iii) and (a), $|S_{(3,5)}| + |S_{(3)}| + |S_{(5)}| = 1$. By 5.4(3b), $fr_f(c) = \frac{8}{9}$. Hence, $ch^*(f) \le 4 - 12 + 3 \cdot \frac{8}{9} + (12 - 3) \cdot \frac{1}{3} < 0$.
Now, if $|S_{(5)}| \ge 1$ then by (iii), $|S_{(3)}| = 0$. By 5.4(4b), if $c \in S_{(5)}$ then $fr_f(c) = \frac{1}{2}$. Hence, $ch^*(f) \le 4 - 12 + 12 \cdot \frac{1}{2} < 0$. If $|S_{(5)}| = 0$, then by 4.5, $|S_{(3)}| \le 3$. By 5.4(1b), if $c \in S_{(3)}$ then $fr_f(c) \le \frac{3}{4}$. Hence, $ch^*(f) \le 4 - 12 + 6 \cdot \frac{3}{4} + (12 - 6) \cdot \frac{1}{3} < 0$.
 
Suppose $|f| = 11$. By 2.3(0), $c$ does not extend $f$ by five, for every $c \in \Pi_f$. By 4.1,
$$t(c) \in T := \{(3), (5), (3,5), (3,5,3), (3,5^3), (6,3,6), (3,6), (6^{656}6), (9,5^3,3), (9,3,6)\}$$
Let $T'' := \{(5), (6^{656}6)\}$. By 5.4, if $c \in \Pi_f$ and $c \in T''$, then $fr(c,f) \le \frac{1}{2}$. Also, by definition of $\mathfrak{S}_F$, $T \setminus T'' \subseteq \mathfrak{S}_F$. We may assume that:
 
- **(a)** $|S_{(6,3,6)}| + |S_{(9,5^3,3)}| + |S_{(9,3,6)}| = 0$. For otherwise let $T' := \{(3), (3,5), (3,5,3), (3,5^3), (6,3,6), (3,6)\}$. By 4.5, $|S_{(6,3,6)}| + |S_{(9,5^3,3)}| + |S_{(9,3,6)}| = 1$. Using 2.3(1), we conclude that $|S_X| = 0$, for every $X \in T'$. Let $c \in S_{(6,3,6)} \cup S_{(9,5^3,3)} \cup S_{(9,3,6)}$ ($|P(c)| = 4$). By 5.4(8a,31,33), $fr_f(c) \le \frac{5}{6}$. Hence, $ch^*(f) \le 4 - 11 + 1 \cdot \frac{10}{3} + (11 - 4) \cdot \frac{1}{2} < 0$.
- **(b)** $|S_{(3,6)}| + |S_{(3,5^3)}| = 0$. For otherwise let $T' := \{(3), (3,5), (3,5,3)\}$. By 2.3(0,1), we see that $|S_{(3,6)}| + |S_{(3,5^3)}| = 1$, and $|S_X| = 0$ for every $X \in T'$. Let $c \in S_{(3,6)} \cup S_{(3,5^3)}$ ($|P(c)| = 3$). By 5.4(6b,5b), $fr_f(c) \le \frac{8}{9}$. Hence, $ch^*(f) \le 4 - 11 + 3 \cdot \frac{8}{9} + (11 - 3) \cdot \frac{1}{2} < 0$.
- **(c)** $|S_{(3,5,3)}| = 0$. For otherwise let $T' := \{(3,5), (3,5,3)\}$. By 4.5(1), $|S_{(3,5,3)}| = 1$, $|S_{(3)}| \le 1$ and $|S_X| = 0$ for every $X \in T'$. In addition, by 2.3(0,2), $|S_{(5)}| = 0$. Let $c \in S_{(3,5,3)}$ ($|P(c)| = 4$). By 5.4 we see that $fr_f(c) = \frac{2}{3}$ and if $c' \in \Pi_f$ and $c' = (3)$ then $fr_f(c') \le \frac{3}{4}$ to $f$. Hence, $ch^*(f) \le 4 - 11 + 4 \cdot \frac{2}{3} + 2 \cdot \frac{3}{4} + (11 - 6) \cdot \frac{1}{2} < 0$.
- **(d)** $|S_{(3,5)}| = 0$. For otherwise by 4.5(1), $|S_{(3,5)}| = 1$, and $|S_{(3)}| \le 1$. Let $c \in S_{(3,5)}$ ($|P(c)| = 3$), and let $F(c) = \{f_1, f_2\}$ such that $|f_1| = 3$ and $|f_2| = 5$. By 2.3(0), $f_1$ is not adjacent to a 9-face, and thus by 5.4(3b), $fr_f(c) = \frac{7}{9}$. Hence, $ch^*(f) \le 4 - 11 + 3 \cdot \frac{7}{9} + 2 \cdot \frac{3}{4} + (11 - 5) \cdot \frac{1}{2} < 0$.
Now, if $|S_{(5)}| + |S_{(6^{656}6)}| \ge 1$, then $|S_{(3)}| \le 1$, and $ch^*(f) \le 4 - 11 + 2 \cdot \frac{3}{4} + (11 - 2) \cdot \frac{1}{2} \le 0$. If $|S_{(5)}| + |S_{(6^{656}6)}| = 0$, then, by 4.5, $|S_{(3)}| \le 4$, and $ch^*(f) \le 4 - 11 + 8 \cdot \frac{3}{4} + (11 - 8) \cdot \frac{1}{3} = 0$.
 
Suppose $|f| = 10$. By 2.3(2) and 2.2(1), $f$ is adjacent to at most one 5-face. Also, $c$ does not extend $f$ by six, for every $c \in \Pi_f$. By 4.1,
$$t(c) \in T := \{(3), (5), (3,5), (3,5^3), (3,5,3), (6,3,6), (3,5,6,3), (3,6), (6^65^66), (3,6,5)\}$$
We may assume that:
 
- **(a)** $|S_{(3,6,5)}| + |S_{(3,5,6,3)}| + |S_{(6^65^66)}| = 0$. For otherwise, by 3.4(1), $|S_{(3,6,5)}| + |S_{(3,5,6,3)}| + |S_{(6^65^66)}| = 1$, and $|S_X| = 0$, for every $X \in T \setminus \{(3,6,5), (3,5,6,3), (6^65^66)\}$. Let $c \in S_{(3,6,5)} \cup S_{(3,5,6,3)} \cup S_{(6^65^66)}$ ($|P(c)| \le 5$). By 5.4(7,10a,21), $fr_f(c) \le \frac{4}{5}$. Hence, $ch^*(f) \le 4 - 10 + 5 \cdot \frac{4}{5} + (10 - 5) \cdot \frac{1}{3} < 0$.
- **(b)** $|S_{(3,6)}| + |S_{(6,3,6)}| = 0$. For otherwise, by 3.4(1), $|S_{(3,6)}| + |S_{(6,3,6)}| = 1$, $|S_{(3)}| \le 1$, and $|S_X| = 0$ for every $X \in T \setminus \{(3), (3,6), (6,3,6)\}$. Let $\{c\} = S_{(3,6)} \cup S_{(6,3,6)}$ ($|P(c)| \le 4$). By 5.4(1c,6,8), $fr_f(c) \le \frac{5}{6}$ and if $c' \in \Pi_f$ with $t(c') = (3)$, then $fr(c',f) \le \frac{2}{3}$. Hence, $ch^*(f) \le 4 - 10 + 4 \cdot \frac{5}{6} + 2 \cdot \frac{2}{3} + (10 - 6) \cdot \frac{1}{3} = 0$.
- **(c)** $|S_{(3,5^3)}| = 0$. For otherwise, by 3.4(1), $|S_{(3,5^3)}| = 1$, $|S_{(3)}| \le 1$, and $|S_X| = 0$ for every $X \in T \setminus \{(3), S_{(3,5^3)}\}$. Let $c \in S_{(3,5^3)}$ ($|P(c)| = 3$). By 5.4, $fr_f(c) = \frac{8}{9}$. Hence, $ch^*(f) \le 4 - 10 + 3 \cdot \frac{8}{9} + 2 \cdot \frac{2}{3} + (10 - 5) \cdot \frac{1}{3} < 0$.
- **(d)** $|S_{(3,5,3)}| = 0$. For otherwise, by 3.4(1), $|S_{(3,5,3)}| = 1$, $|S_{(3)}| \le 2$, and $|S_X| = 0$ for every $X \in T \setminus \{(3), (3,5,3)\}$. Let $\{c\} = S_{(3,5,3)}$ ($|P(c)| = 4$). By 5.4(4), $fr_f(c) = \frac{2}{3}$. Hence, $ch^*(f) \le 4 - 10 + 4 \cdot \frac{2}{3} + 4 \cdot \frac{2}{3} + (10 - 8) \cdot \frac{1}{3} = 0$.
- **(e)** $|S_{(3,5)}| = 0$. For otherwise, by 3.4(1), $|S_{(3,5)}| = 1$, $|S_{(3)}| \le 2$, and $|S_X| = 0$ for every $X \in T \setminus \{(3), (3,5)\}$. Let $\{c\} = S_{(3,5)}$, and let $F(c) = \{f_1, f_2\}$ where $|f_1| = 3$ and $|f_2| = 5$. By 2.3(0), $f_1$ is not adjacent to a 9-face, and hence by 5.4(3b), $fr_f(c) = \frac{7}{9}$. As $|P(c)| = 3$, then $ch^*(f) \le 4 - 10 + 3 \cdot \frac{7}{9} + 4 \cdot \frac{2}{3} + (10 - 7) \cdot \frac{1}{3} = 0$.
- **(f)** $|S_{(5)}| = 0$. For otherwise, by 4.5(2), $|S_{(5)}| = 1$, $|S_{(3)}| \le 2$, and $|S_{(6^65^66)}| = 0$. Let $\{c\} = S_{(5)}$ ($|P(c)| = 2$). By 5.4(2), $fr_f(c) = \frac{1}{2}$. Hence, $ch^*(f) \le 4 - 10 + 2 \cdot \frac{1}{2} + 4 \cdot \frac{2}{3} + (10 - 6) \cdot \frac{1}{3} < 0$.
It follows, that if $c \in \Pi_f$, then $t(c) = (3)$. By 4.5, $|S_{(3)}| \le 5$. Note that by 5.4(1c), if $v \in V(f)$ then $v$ sends to $f$ a charge of at least $\frac{3}{5}$ and at most $\frac{2}{3}$. If $|S_{(3)}| \le 4$, then $ch^*(f) \le 4 - 10 + 8 \cdot \frac{2}{3} + (10 - 8) \cdot \frac{1}{3} \le 0$. If $|S_{(3)}| = 5$, then by 2.3(0), $f$ is not adjacent to a 10-face. By 5.4(1c), $ch_f(c) = \frac{6}{5}$. Hence, $ch^*(f) \le 4 - 10 + 5 \cdot \frac{6}{5} = 0$.
 
Suppose $|f| = 9$. $c$ does not extend $f$ by seven, for every $c \in \Pi_f$. By 4.1, together with 2.8, 2.15 and 2.2(1), we conclude that
$$t(c) \in T := \{(3), (5), (3,5), (3,5^3), (3,5,3), (6,3,6), (3,5,6,3), (3,6), (3,6,6,3), (3,6,5), (6^{\frac{9}{3}}6)\}$$
We may assume that:
 
- **(a)** $|S_{(6^{\frac{9}{3}}6)}| = 0$. For otherwise, by 3.4(4) and 2.3(0), it follows that $|S_X| = 0$, for every $X \in T \setminus \{(3), (6^{\frac{9}{3}}6)\}$. By 5.4, if $c \in \Pi_f$ and $t(c) \in \{(3), (6^{\frac{9}{3}}6)\}$, then $fr_f(c) \le \frac{5}{9}$. Hence, $ch^*(f) \le 4 - 9 + 9 \cdot \frac{5}{9} \le 0$.
- **(b)** $|S_{(3,6,6,3)}| = 0$. For otherwise, by 4.5(2), $|S_{(3,6,6,3)}| = 1$, and $|S_X| = 0$, for every $X \in T \setminus \{(3,6,6,3)\}$. Let $c \in S_{(3,6,6,3)}$ ($|P(c)| = 5$). By 5.4(13), $fr_f(c) = \frac{3}{5}$. Hence, $ch^*(f) \le 4 - 9 + 5 \cdot \frac{3}{5} + (9 - 5) \cdot \frac{1}{3} < 0$.
- **(c)** $|S_{(3,6,5)}| + |S_{(3,5,6,3)}| = 0$. For otherwise, by 4.5, $|S_{(3,6,5)}| + |S_{(3,5,6,3)}| = 1$, $|S_X| = 0$, for every $X \in T \setminus \{(3,6,5), (3,5,6,3), (3)\}$, and $|S_{(3)}| \le 1$. Let $c \in S_{(3,6,5)} \cup S_{(3,5,6,3)}$ ($|P(c)| \le 5$). By 5.4(7,10), $fr_f(c) \le \frac{2}{3}$. Hence, $ch^*(f) \le 4 - 9 + 5 \cdot \frac{2}{3} + 2 \cdot \frac{1}{2} + (9 - 7) \cdot \frac{1}{3} = 0$.
- **(d)** $|S_{(3,5^3)}| + |S_{(3,6)}| + |S_{(6,3,6)}| = 0$. For otherwise, by 4.5(2), $|S_{(3,5^3)}| + |S_{(3,6)}| + |S_{(6,3,6)}| = 1$, $|S_{(3)}| \le 2$, and $|S_X| = 0$, for every $X \in T \setminus \{(3,5^3), (3,6), (6,3,6), (3)\}$. Let $c \in S_{(3,5^3)} \cup S_{(3,6)} \cup S_{(6,3,6)}$ ($|P(c)| \le 4$). By 5.4, $fr_f(c) \le \frac{2}{3}$, and if $c' \in \Pi_f$ with $t(c') = (3)$ then $fr(c',f) = \frac{1}{2}$. Hence, $ch^*(f) \le 4 - 9 + 4 \cdot \frac{2}{3} + 4 \cdot \frac{1}{2} + (9 - 8) \cdot \frac{1}{3} = 0$.
- **(e)** $|S_{(3,5,3)}| = 0$. For otherwise, we have that $1 \le |S_{(3,5,3)}| \le 2$. If $|S_{(3,5,3)}| = 2$, then by 4.5(2), $|S_X| = 0$ for every $X \in T \setminus \{(3,5,3)\}$. Hence, $ch^*(f) \le 4 - 9 + 2 \cdot 4 \cdot \frac{7}{12} + 1 \cdot \frac{1}{3} \le 0$. If $|S_{(3,5,3)}| = 1$, then if $|S_{(3,5)}| = 1$, $ch^*(f) \le 4 - 9 + 4 \cdot \frac{7}{12} + 3 \cdot \frac{2}{3} + (9 - 7) \cdot \frac{1}{3} \le 0$, and if $|S_{(3,5)}| = 0$ then $ch^*(f) \le 4 - 9 + \frac{7}{3} + 5 \cdot \frac{1}{2} < 0$.
- **(f)** $|S_{(3,5)}| = 0$. For otherwise, we have that $1 \le |S_{(3,5)}| \le 2$. If $|S_{(3,5)}| = 2$, then $|S_X| = 0$, for every $X \in T \setminus \{(3,5)\}$, and $ch^*(f) \le 4 - 9 + 2 \cdot 3 \cdot \frac{2}{3} + 3 \cdot \frac{1}{3} \le 0$. Suppose then that $|S_{(3,5)}| = 1$. If $|S_{(5)}| = 1$ then $|S_X| = 0$, for every $X \in T \setminus \{(3,5), (5)\}$ and $ch^*(f) \le 4 - 9 + 3 \cdot \frac{2}{3} + 2 \cdot \frac{1}{2} + (9 - 5) \cdot \frac{1}{3} \le 0$. If $|S_{(5)}| = 0$, then $|S_{(3)}| \le 3$, and $ch^*(f) \le 4 - 9 + 2 + 1 \cdot 3 = 0$.
It follows that if $|S_X| \ge 1$, for some $X \in T$ then $X \in \{(3), (5)\}$. By 5.4(1a,2), $ch^*(f) \le 4 - 9 + 4 \cdot 1 + 1 \cdot \frac{1}{3} < 0$. $\square$
 
**5.7.** If $|\Pi_{\mathfrak{S}_P}| \le 1$, then $ch^*(f) \le 0$.
 
*Proof.* By the definition of $\mathfrak{S}_P$ and 5.4 we may assume the following:
 
- **(i)** If there exists a cluster $c \in \Pi_f$ such that $t(c) \in \mathfrak{S}_P$ then every $v \in V(P(c))$ sends to $f$ a charge of at most $\frac{17}{18}$.
- **(ii)** In the particular case that $c \in \Pi_f$ and $t(c) \in \{(3, 6, 6, 3, 6, 6, 3), (5^3, 3, 9, 5, 9, 5^3, 3)\}$ then every $v \in V(P(c))$ sends to $f$ a charge of at most $\frac{5}{6}$; and
- **(iii)** If there exists a cluster $c \in \Pi_f$ such that $t(c) \in \mathfrak{S}_{all} \setminus \mathfrak{S}_P$, then every $v \in V(P(c))$ sends to $f$ a charge of at most $\frac{2}{3}$.
If $|\Pi_f(\mathfrak{S}_P)| = 0$, then by (iii) and (5), if $v \in V(f)$, then $v$ sends to $f$ a charge of at most $\frac{2}{3}$. Hence, $ch^*(f) \le 4 - |f| + \frac{2}{3}(|f|)$, and for $|f| \ge 17$, $ch^*(f) \le 0$. Suppose that $|\Pi_f(\mathfrak{S}_P)| = 1$. If $t(c) \in \{(3, 6, 6, 3, 6, 6, 3), (5^3, 3, 9, 5, 9, 5^3, 3)\}$ then $|P(c)| = 8$. By (i), (ii) and (5), $ch^*(f) \le 4 - |f| + 8 \cdot \frac{5}{6} + \frac{2}{3}(|f| - 8)$ and for $|f| \ge 17$, $ch^*(f) \le 0$.
 
If $t(c) \notin \{(3, 6, 6, 3, 6, 6, 3), (5^3, 3, 9, 5, 9, 5^3, 3)\}$, then $|P(c)| \le 6$. By (i), (ii) and (5), $ch^*(f) \le 4 - |f| + 6 \cdot \frac{17}{18} + \frac{2}{3}(|f| - 6)$ and for $|f| \ge 17$, $ch^*(f) \le 0$. $\Box$
 
---
 
As $\Pi_f(\mathfrak{S}_P) \subseteq \Pi_f(\mathfrak{S}_F)$, by 5.7, $|\Pi_{\mathfrak{S}_P}|, |\Pi_{\mathfrak{S}_F}| \ge 2$ which we may assume henceforth.
 
For every $X \in \mathfrak{S}_{all}$ let
$$S_X = \{c \in \Pi_f : t(c) = X\} \tag{11}$$
 
By 3.4(1),
$$|f| = |V_s| + \sum_{c \in \Pi_f} |P(c)| = |V_s| + \sum_{X \in \mathfrak{S}_{all}} |S_X| \cdot |P(X)| \tag{12}$$
 
Using (11) and the definition of $\mathfrak{S}_{all}$, (12) can be written as follows:
 
$$
\begin{aligned}
{}|f| &= |V_s| + \sum_{X \in \mathfrak{S}_{all}} (|S_X| \cdot |P(X)|) \\
&= |V_s| + 2 \cdot |S_{(3)}| + 3 \cdot |S_{(3,5)}| + 2 \cdot |S_{(5)}| + 3 \cdot |S_{(3,5^3)}| + 4 \cdot |S_{(3,5,3)}| + 4 \cdot |S_{(6,3,6)}| \\
&\quad + 5 \cdot |S_{(6,3,6,5)}| + 5 \cdot |S_{(3,6,6,3)}| + 5 \cdot |S_{(3,5,6,3)}| + 6 \cdot |S_{(6,3,6,6,3)}| + 6 \cdot |S_{(6,3,6,5,3)}| \\
&\quad + 3 \cdot |S_{(3,6)}| + 3 \cdot |S_{(6^{\underline{3}}6)}| + 4 \cdot |S_{(6^{\underline{3}}6,5)}| + 5 \cdot |S_{(6^{\underline{3}}6,5,3)}| + 3 \cdot |S_{(6^{656}6)}| \\
&\quad + 4 \cdot |S_{(6^65^66)}| + 4 \cdot |S_{(3,6,5)}| + 5 \cdot |S_{(6^{\underline{3}}6,6,3)}| + 5 \cdot |S_{(9,3,5,3)}| + 6 \cdot |S_{(3,9,3,5,3)}| \\
&\quad + 5 \cdot |S_{(3,9,3,5)}| + 5 \cdot |S_{(5,3,9,3,5)}| + 4 \cdot |S_{(9,3,5^3)}| + 5 \cdot |S_{(3,9,3,5^3)}| + 5 \cdot |S_{(5,9,3,5^3)}| \\
&\quad + 6 \cdot |S_{(5,3,9,3,5^3)}| + 6 \cdot |S_{(5^3,3,9,3,5^3)}| + 4 \cdot |S_{(9,5^3,3)}| + 5 \cdot |S_{(3,9,5^3,3)}| + 8 \cdot |S_{(3,6,6,3,6,6,3)}| \\
&\quad + 3 \cdot |S_{(6^{\frac{9}{3}}6)}| + 6 \cdot |S_{(3,6,5,6,3)}| + 4 \cdot |S_{(9,3,6)}| + 5 \cdot |S_{(3,9,3,6)}| + 8 \cdot |S_{(5^3,3,9,5,9,3,5^3)}|
\end{aligned} \tag{13}
$$
 
For $\mathfrak{S} \in \{\mathfrak{S}_P, \mathfrak{S}_F\}$ let
$$\Pi_f(\mathfrak{S}) = \{c \in \Pi_f : t(c) \in \mathfrak{S}\} \tag{14}$$
 
By 4.5(1), if $|f| \ge 9$ and $|\Pi_f(\mathfrak{S}_P)| \ge 2$, then
$$\sum_{X \in \mathfrak{S}_P} |S_X| \cdot M_X < \alpha(|f|) - |f| - 6 \cdot \beta(|f|, |S_{(6^{\underline{3}}6)}|, |S_{(6^{\underline{3}}6,5)}|, |S_{(6^{\frac{9}{3}}6)}|) \tag{15}$$
 
By 4.5(2), if $k \in \{17, 18\}$ and $|\Pi_f(\mathfrak{S}_F)| \ge 2$ then
$$\sum_{X \in \mathfrak{S}_F} |S_X| \cdot M_X < \alpha(|f|) - |f| - 6 \cdot \beta(|f|, |S_{(6^{\underline{3}}6)}|, |S_{(6^{\underline{3}}6,5)}|, |S_{(6^{\frac{9}{3}}6)}|) \tag{16}$$
 
We wish to write (15) and (16) in terms of the variables, $\{S_X\}_{X \in \mathfrak{S}_{all}}$. By the definition of $\mathfrak{S}_P$, (15) can be written as follows:
 
$$\begin{aligned}
&1 \cdot |S_{(3)}| + 3 \cdot |S_{(3,5)}| + 4 \cdot |S_{(3,5^3)}| + 3 \cdot |S_{(3,5,3)}| + 4 \cdot |S_{(6,3,6)}| + 7 \cdot |S_{(6,3,6,5)}| \\
&+ 6 \cdot |S_{(3,6,6,3)}| + 5 \cdot |S_{(3,5,6,3)}| + 8 \cdot |S_{(6,3,6,6,3)}| + 7 \cdot |S_{(6,3,6,5,3)}| + 7 \cdot |S_{(6^{\underline{3}}6,5,3)}| \\
&+ 8 \cdot |S_{(6^{\underline{3}}6,6,3)}| + 8 \cdot |S_{(9,3,5,3)}| + 8 \cdot |S_{(3,9,3,5,3)}| + 7 \cdot |S_{(3,9,3,5)}| + 7 \cdot |S_{(5,3,9,3,5)}| \\
&+ 8 \cdot |S_{(9,3,5^3)}| + 8 \cdot |S_{(3,9,3,5^3)}| + 7 \cdot |S_{(5,9,3,5^3)}| + 8 \cdot |S_{(5,3,9,3,5^3)}| + 9 \cdot |S_{(5^3,3,9,3,5^3)}| \\
&+ 8 \cdot |S_{(9,5^3,3)}| + 9 \cdot |S_{(3,9,5^3,3)}| + 10 \cdot |S_{(3,6,6,3,6,6,3)}| + 8 \cdot |S_{(3,6,5,6,3)}| + 7 \cdot |S_{(9,3,6)}| \\
&+ 7 \cdot |S_{(3,9,3,6)}| + 14 \cdot |S_{(5^3,3,9,5,9,3,5^3)}| < \alpha(|f|) - |f| - 6\beta(|f|, |S_{(6^{\underline{3}}6)}|, |S_{(6^{\underline{3}}6,5)}|, |S_{(6^{\underline{9}}6)}|)
\end{aligned} \tag{17}$$
 
By the definition of $\mathfrak{S}_F$, (16) can be written as follows:
 
$$\begin{aligned}
&3 \cdot |S_{(3,6)}| + 4 \cdot |S_{(3,6,5)}| + 1 \cdot |S_{(3)}| + 3 \cdot |S_{(3,5)}| + 4 \cdot |S_{(3,5^3)}| + 3 \cdot |S_{(3,5,3)}| \\
&+ 4 \cdot |S_{(6,3,6)}| + 7 \cdot |S_{(6,3,6,5)}| + 6 \cdot |S_{(3,6,6,3)}| + 5 \cdot |S_{(3,5,6,3)}| + 8 \cdot |S_{(6,3,6,6,3)}| \\
&+ 7 \cdot |S_{(6,3,6,5,3)}| + 7 \cdot |S_{(6^{\underline{3}}6,5,3)}| + 8 \cdot |S_{(6^{\underline{3}}6,6,3)}| + 8 \cdot |S_{(9,3,5,3)}| + 8 \cdot |S_{(3,9,3,5,3)}| \\
&+ 7 \cdot |S_{(3,9,3,5)}| + 7 \cdot |S_{(5,3,9,3,5)}| + 8 \cdot |S_{(9,3,5^3)}| + 8 \cdot |S_{(3,9,3,5^3)}| + 7 \cdot |S_{(5,9,3,5^3)}| \\
&+ 8 \cdot |S_{(5,3,9,3,5^3)}| + 9 \cdot |S_{(5^3,3,9,3,5^3)}| + 8 \cdot |S_{(9,5^3,3)}| + 9 \cdot |S_{(3,9,5^3,3)}| + 10 \cdot |S_{(3,6,6,3,6,6,3)}| \\
&+ 7 \cdot |S_{(9,3,6)}| + 7 \cdot |S_{(3,9,3,6)}| + 8 \cdot |S_{(3,6,5,6,3)}| + 14 \cdot |S_{(5^3,3,9,5,9,3,5^3)}| \\
&< \alpha(|f|) - |f| - 6\beta(|f|, |S_{(6^{\underline{3}}6)}|, |S_{(6^{\underline{3}}6,5)}|, |S_{(6^{\underline{9}}6)}|)
\end{aligned} \tag{18}$$
 
Next the proof continues according to the following sketch. For each value of $|f|$, $17 \le |f| \le 71$, an integer program (IP henceforth) of the following form is constructed.
 
$$
\text{maximize}(total(f)) \tag{19}
$$
 
subject to:
1. (13), and
2. (18) if $|f| \in \{17, 18\}$, or (17) if $19 \le |f| \le 71$, and
3. Additional constraints based on the exact value of $|f|$.
For each value of $|f|$ from 17 to 71, it will be shown that the maximum value of the expression in (19) is at most $|f| - 4$. Hence by (9), $ch^*(f) \le 0$.
 
The first step is to derive an upper bound for $total(f)$ in terms of the variables $\{S_X\}_{X \in \mathfrak{S}_{all}}$. Let $c \in \Pi_f$. If $t(c) \in \mathfrak{S}_{all} \setminus \{(3), (3,5)\}$, then by 5.4, $ch_f(c)$ attains a unique value when $17 \le |f| \le 71$. If $t(c) \in \{(3), (3,5)\}$, then $ch_f(c)$ attains several values, depending on the faces adjacent to the faces of $F(c)$. Using 5.4(1, 2), $S_{(3)}$ and $S_{(3,5)}$ are partitioned as follows:
 
Let $S_{(3)}^{3/2}, S_{(3)}^{7/5}, S_{(3)}^{4/3} \subseteq S_{(3)}$ be a partition of $S_{(3)}$ into three subsets, sending a charge of $\frac{3}{2}$, $\frac{7}{5}$ and $\frac{4}{3}$ to $f$, respectively. Let $S_{(3,5)}^{8/3}, S_{(3,5)}^{7/3} \subseteq S_{(3,5)}$ be a partition of $S_{(3,5)}$, into two subsets, sending a charge of $\frac{8}{3}$ and $\frac{7}{3}$ to $f$, respectively. By definition:
$$|S_{(3)}| = |S_{(3)}^{3/2}| + |S_{(3)}^{7/5}| + |S_{(3)}^{4/3}| \tag{20}$$
$$|S_{(3,5)}| = |S_{(3,5)}^{8/3}| + |S_{(3,5)}^{7/3}| \tag{21}$$
 
The following easily follows from the definition of $\Pi_f$, 5.4(1, 2) and 2.2(1).
 
**5.8.** *(Assuming $|f| \ge 11$, as in §5 where $17 \le |f| \le 71$.)*

1. Suppose $c \in S_{(3)}^{3/2} \cup S_{(3,5)}^{8/3}$. Then there exists a $9$-face $g$ adjacent to $f$ such that $g \notin \operatorname{Chain}(c')$ for every $c' \in \Pi_f$, and:
   * if $c \in S_{(3,5)}^{8/3}$, then $g \notin F(c')$ for every $c' \in \Pi_f$;
   * if $c \in S_{(3)}^{3/2}$, then $g \notin F(c')$ for every $c' \in \Pi_f \setminus S_{(6^{\underline{9}}6)}$ (in particular, for every $c' \in \Pi_f(\mathfrak{S}_F)$).
2. Suppose $|S_{(3,5)}^{8/3}| \ge 2$ and let $c_1, c_2 \in S_{(3,5)}^{8/3}$ be distinct. Let $g_1, g_2 \in F(G)$ such that for $i = 1, 2$, $|V(g_i)| = 9$, $V(g_i) \cap V(c_i) \ne \emptyset$, and $c_i' = g_i \cup c_i$ is a cluster of $f$ of type $(9, 3, 5)$. Then, $c_1$ and $c_2$ are disjoint.

*Proof.*

**(1)** By Lemma 5.4(1b.i, 3b) and the definitions of $S_{(3)}^{3/2}$ and $S_{(3,5)}^{8/3}$, $F(c)$ contains a $3$-face $f_1$ adjacent to both $f$ and a $9$-face $g$. Since $|f_1| = 3$, the edges $E(f_1) \cap E(f)$ and $E(f_1) \cap E(g)$ share a vertex $v \in V(f_1)$. Because $G$ is cubic, the third edge at $v$ lies in $E(f) \cap E(g)$, so $g$ is adjacent to $f$ and $v \in V(P(c))$.

Clearly $g \notin F(c)$ since $t(c) \in \{(3), (3,5)\}$ contains no $9$-face. Suppose $g \in F(c')$ for some $c' \in \Pi_f \setminus \{c\}$. By inspection of $\mathfrak{S}_{\text{all}}$ (§7.1), the only cluster types containing a $9$-face are those in $\mathfrak{S}^9$ (which includes $\mathfrak{S}_C^9$) and $(6^{\underline{9}}6)$:
* If $t(c') \in \mathfrak{S}^9$, then every $9$-face of $c'$ lies on $\partial f$. By Lemma 1.3, its unique edge on $f$ belongs to $P(c')$, so $v \in V(P(c)) \cap V(P(c'))$, contradicting Lemma 3.4(1).
* If $t(c') = (6^{\underline{9}}6)$, then its only $9$-face is the upper face $f_4 \notin \operatorname{Chain}(c')$, so $g \notin \operatorname{Chain}(c')$. Moreover, when $c \in S_{(3,5)}^{8/3}$, $t(c) \ne (3)$, so Lemma 3.9 gives $V(c) \cap V(c') = \emptyset$, contradicting $v \in V(f_1) \cap V(g) \subseteq V(c) \cap V(c')$.

Hence $g \notin \operatorname{Chain}(c')$ for every $c' \in \Pi_f$; if $c \in S_{(3,5)}^{8/3}$, then $g \notin F(c')$ for every $c' \in \Pi_f$; and if $c \in S_{(3)}^{3/2}$, then $g \notin F(c')$ for every $c' \in \Pi_f \setminus S_{(6^{\underline{9}}6)}$.

**(2)** Write $F(c_i) = \{t_i, p_i\}$ with $|t_i| = 3$ and $|p_i| = 5$ for $i = 1, 2$.
1. **$c_1 \cap c_2 = \emptyset$:** Immediate from Lemma 3.4(3), since $(3, 5) \in \mathfrak{S}_P$.
2. **$g_1 \ne g_2$:** If $g_1 = g_2 =: g$, then $t_1$ and $t_2$ are both 3-faces adjacent to $f$ and $g$, so they occupy the two endpoints of $E(g) \cap E(f)$. Together with $c_1 \cap c_2 = \emptyset$ and Lemma 1.3, $c_1 \cup g \cup c_2$ is a cluster of $f$ of type $(5, 3, 9, 3, 5) \in \mathfrak{S}_{\text{all}}$ properly containing $c_1$, contradicting $c_1 \in \Pi_f$.
3. **$g_1 \cap g_2 = \emptyset$:** Immediate from Corollary 2.3(5) (no two 9-faces are adjacent).
4. **$g_1 \cap c_2 = \emptyset$ (and symmetrically $g_2 \cap c_1 = \emptyset$):**
   * $g_1$ cannot touch $t_2$, because $t_2$ is a 3-face whose only three adjacent faces are $f, p_2, g_2$, and $g_1 \notin \{f, p_2, g_2\}$.
   * Suppose $g_1$ is adjacent to $p_2$. Since $t_1$ is a 3-face adjacent to $f, g_1, p_1$, its apex (off $f$) is incident to $g_1, t_1, p_1$, so cubicity forces $g_1$ and $p_1$ to be adjacent. Because $c_1 \cap c_2 = \emptyset$ and $g_1 \cap t_2 = \emptyset$, the four distinct faces $\{t_2, p_2, g_1, p_1\}$ induce a 4-vertex path $t_2 - p_2 - g_1 - p_1$ in $G^*$ (a dual tree). By Lemma 2.2(1), $3 + 5 + 9 + 5 = 22 = 2(4 - 1) + 16$ produces a 16-cycle, contradicting Corollary 2.3(0).

Hence $c_1' = g_1 \cup c_1$ and $c_2' = g_2 \cup c_2$ are disjoint. $\square$


Using 5.4, (20), (21), we obtain the following upper bound for $total(f)$:
 
$$
\begin{aligned}
total(f) &= \sum_{c \in \Pi_f} ch_f(c) + \frac{1}{3} \cdot |V_s| \\
&\le \frac{1}{3}|V_s| + \frac{3}{2} \cdot |S_{(3)}^{3/2}| + \frac{7}{5} \cdot |S_{(3)}^{7/5}| + \frac{4}{3} \cdot |S_{(3)}^{4/3}| + \frac{8}{3} \cdot |S_{(3,5)}^{8/3}| + \frac{7}{3} \cdot |S_{(3,5)}^{7/3}| + 1 \cdot |S_{(5)}| \\
&\quad + \frac{8}{3} \cdot |S_{(3,5^3)}| + \frac{8}{3} \cdot |S_{(3,5,3)}| + \frac{10}{3} \cdot |S_{(6,3,6)}| + 4 \cdot |S_{(6,3,6,5)}| + \frac{11}{3} \cdot |S_{(3,6,6,3)}| + 4 \cdot |S_{(3,5,6,3)}| \\
&\quad + 5 \cdot |S_{(6,3,6,6,3)}| + \frac{16}{3} \cdot |S_{(6,3,6,5,3)}| + 2 \cdot |S_{(3,6)}| + 2 \cdot |S_{(6^{\underline{3}}6)}| + \frac{8}{3} \cdot |S_{(6^{\underline{3}}6,5)}| + 4 \cdot |S_{(6^{\underline{3}}6,5,3)}| \\
&\quad + \frac{7}{6} \cdot |S_{(6^{656}6)}| + 2 \cdot |S_{(6^65^66)}| + \frac{8}{3} \cdot |S_{(3,6,5)}| + \frac{11}{3} \cdot |S_{(6^{\underline{3}}6,6,3)}| + 3\frac{2}{3} \cdot |S_{(9,3,5,3)}| \\
&\quad + \frac{29}{6} \cdot |S_{(3,9,3,5,3)}| + \frac{25}{6} \cdot |S_{(3,9,3,5)}| + \frac{16}{3} \cdot |S_{(5,3,9,3,5)}| + \frac{19}{6} \cdot |S_{(9,3,5^3)}| + \frac{13}{3} \cdot |S_{(3,9,3,5^3)}| \\
&\quad + \frac{23}{6} \cdot |S_{(5,9,3,5^3)}| + \frac{11}{2} \cdot |S_{(5,3,9,3,5^3)}| + \frac{17}{3} \cdot |S_{(5^3,3,9,3,5^3)}| + 3 \cdot |S_{(9,5^3,3)}| + \frac{25}{6} \cdot |S_{(3,9,5^3,3)}| \\
&\quad + \frac{20}{3} \cdot |S_{(3,6,6,3,6,6,3)}| + \frac{5}{3} \cdot |S_{(6^{\frac{9}{3}}6)}| + \frac{13}{3} \cdot |S_{(3,6,5,6,3)}| + \frac{8}{3} \cdot |S_{(9,3,6)}| + \frac{23}{6} \cdot |S_{(3,9,3,6)}| \\
&\quad + \frac{20}{3} \cdot |S_{(5^3,3,9,5,9,3,5^3)}|
\end{aligned} \tag{22}
$$
 
In some parts of the proof that follows, a computer was used for solving certain IPs. All IPs were solved by the second author by a simple C program that maximizes the objective function through a simple brute-force search over all possible values of the set of variables, and checked by the first author by using Maple's `LPSolve` function.
 
Suppose $|f| \in \{20, \ldots, 71\}$. The following IP is constructed:
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (17), (20) and (21).
 
By solving it, we obtain that $total(f) \le |f| - 4$ for each $|f| \in \{20, \ldots, 71\}$.
 
Suppose $|f| = 19$. The proof follows by solving an IP which is identical to the one constructed above but with the following additional constraint:
 
$$
{}|S_{(3,5)}^{8/3}| \le 1 \tag{23}
$$
 
For the correctness of (23), suppose to the contrary that $|S_{(3,5)}^{8/3}| \ge 2$, and let $c_1, c_2 \in S_{(3,5)}^{8/3}$ be distinct. By 5.8(2), there exist disjoint clusters $c_1' = g_1 \cup c_1$ and $c_2' = g_2 \cup c_2$ of $f$ of type $(9,3,5)$, where $|g_i| = 9$ and $F(c_i) = \{t_i, p_i\}$ with $|t_i| = 3$, $|p_i| = 5$. By Lemma 1.3, $g_1$ shares a single edge $e_1$ with $f$, so $Q_1 := \partial g_1 - e_1$ is an $8$-edge detour replacing $e_1$ on $\partial f$ (extending length by $+7$). Similarly, $g_2$ and $t_2$ are consecutive on $f$ along a $2$-edge path $P_2 \subseteq \partial f$ and share one edge, so $\partial(g_2 \cup t_2)$ is a $10$-cycle and $Q_2 := \partial(g_2 \cup t_2) - P_2$ is an $8$-edge detour replacing $P_2$ on $\partial f$ (extending length by $+6$). Since $g_1 \subseteq c_1'$ and $g_2 \cup t_2 \subseteq c_2'$ are vertex-disjoint and meet $\partial f$ only along $e_1$ and $P_2$ respectively (by Lemma 1.3), replacing $e_1$ by $Q_1$ and $P_2$ by $Q_2$ on $\partial f$ yields a simple cycle of length $19 + 7 + 6 = 32$ in $f \cup c_1' \cup c_2' \subseteq G$; a contradiction.
 
Suppose $|f| \in \{17, 18\}$. For these two values, maximizing $total(f)$ is done by solving a sequence of IPs based on the value of $|S_{(3)}^{3/2}| + |S_{(3,5)}^{8/3}|$.
 
**Case 1.** Suppose
 
$$
{}|S_{(3)}^{3/2}| + |S_{(3,5)}^{8/3}| = 0 \tag{24}
$$
 
We split this into two cases.
 
**Case 1.1.** Suppose
 
$$
{}|S_{(6,3,6)}| \le 1 \tag{25}
$$
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (18), (20), (21), (24) and (25).
 
**Case 1.2.** Suppose
 
$$
{}|S_{(6,3,6)}| \ge 2 \tag{26}
$$
 
It will be shown below that
 
$$
{}|S_{(3)}^{7/5}| = 0 \tag{27}
$$
 
Then, the proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (18), (20), (21), (24), (26), (27).
 
Correctness of (27) is verified as follows. Let $c_1, c_2 \in S_{(6,3,6)}$ be distinct. Suppose for a contradiction that $|S_{(3)}^{7/5}| \ge 1$ and let $c_3 \in S_{(3)}^{7/5}$. By 3.4(2), $c_1$ and $c_2$ are disjoint. By definition of $S_{(3)}^{7/5}$, there exists a 10-face, $f_1$, such that $c_3' = f_1 \cup c_3$, is a cluster of $f$ of type $(3, 10)$. By 3.14(2), $c_i$ and $c_3'$ are disjoint, for $i = 1, 2$. But then $c_1 \cup c_2 \cup c_3' \subseteq G$ contains a 32-cycle; a contradiction.
 
**Case 2.** Suppose
 
$$
{}|S_{(3)}^{3/2}| + |S_{(3,5)}^{8/3}| \ge 1 \tag{28}
$$
 
**Case 2.1.** Suppose first that
 
$$
{}|S_{(3,5)}^{8/3}| = 0 \tag{29}
$$
 
Consider $S_{(3)}^{3/2}$. By definition, if $c \in S_{(3)}^{3/2}$, then there exists a 9-face adjacent to $f$ and to the 3-face of $F(c)$. Define $A$ to be the set of all such 9-faces, i.e.,
 
$$
A = \{g \in \Gamma(f) : |g| = 9 \text{ and there exists } c \in S_{(3)}^{3/2} \text{ such that } V(g) \cap V(c) \ne \emptyset\}
$$
 
By 2.2(3), 2.3(1,5), and as $|f| \in \{17, 18\}$ and $G$ contains no 32-cycles, it follows that $|A| \le 2$. Hence,
 
$$
{}|S_{(3)}^{3/2}| \le 4 \tag{30}
$$
 
The rest is a case analysis on $|S_{(3)}^{3/2}|$.
 
**Case 2.1.1.** Suppose
 
$$
3 \le |S_{(3)}^{3/2}| \le 4 \tag{31}
$$
 
In this case $|A| = 2$. Hence, there exist distinct clusters $c_1$ and $c_2$ such that $t(c_1) = (3, 9, 3)$ and $t(c_2) \in \{(3, 9), (3, 9, 3)\}$. By 2.3(1,5), $c_1$ and $c_2$ are disjoint. Observe that if $g$ is a 3-face adjacent to $f$, then $g \in F(c_1)$ or $g \in F(c_2)$, for otherwise $G$ contains a 32-cycle. By 3.14(1) and 2.3(0), it follows that
 
$$
{}|S_{(3,5^3)}|, |S_{(6,3,6)}|, |S_{(6,3,6,5)}| = 0 \tag{32}
$$
 
Next it is seen that
 
$$
{}|S_{(3)}^{7/5}| = 0 \tag{33}
$$
 
For suppose that $|S_{(3)}^{7/5}| \ge 1$. Let $c \in S_{(3)}^{7/5}$, $F(c) = \{g\}$ and $g_1$ be the 10-face adjacent to $f$ and $g$. By 2.3(6), $g \notin F(c_1) \cup F(c_2)$, and $g$ is not adjacent to any of the faces of $A$. It follows that $G[E(g) \cup E(c_1) \cup E(c_2)]$ contains a 32-cycle, a contradiction. Hence (33) holds.
 
By 5.8(1) and the same considerations as above, it follows that
 
$$
{}|S_{(3,9,3,5^3)}|, |S_{(5,3,9,3,5^3)}|, |S_{(5^3,3,9,3,5^3)}| = 0 \tag{34}
$$
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (18), (20), (21), (29), (31), (32), (33) and (34).
 
**Case 2.1.2.** Suppose that
 
$$
1 \le |S_{(3)}^{3/2}| \le 2 \tag{35}
$$
 
Let $c \in S_{(3)}^{3/2}$. Let $F(c) = \{g\}$, and let $g_1$ be the 9-face adjacent to $f$ and $g$. Let $\hat{c} = g \cup f$ be a cluster of type $(3, 9)$. It is seen that
 
$$
{}|S_{(3,9,3,5^3)}|, |S_{(5,3,9,3,5^3)}|, |S_{(5^3,3,9,3,5^3)}| = 0 \tag{36}
$$
 
For suppose that at least one of the sets $S_{(3,9,3,5^3)}$, $S_{(5,3,9,3,5^3)}$ and $S_{(5^3,3,9,3,5^3)}$ is of size at least one. Let $c \in S_{(3,9,3,5^3)} \cup S_{(5,3,9,3,5^3)} \cup S_{(5^3,3,9,3,5^3)}$. Then $c$ contains a sub-cluster, $c'$, of type $(3,9,3,5^3)$ (possibly $c = c'$). By 3.14(1), $\hat{c}$ and $c'$ are disjoint. But then $f \cup \hat{c} \cup c$ contains a 32-cycle, a contradiction. Hence (36) holds.
 
Next the proof of this case continues by considering the value $|S_{(3,5^3)}| + |S_{(3,5,6,3)}| + |S_{(6,3,6)}|$.
 
**Case 2.1.2.1.** Suppose
 
$$
{}|S_{(3,5^3)}| + |S_{(3,5,6,3)}| + |S_{(6,3,6)}| = 0 \tag{37}
$$
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (18), (20), (21), (28), (29), (35), (36), and (37).
 
**Case 2.1.2.2.** Suppose
 
$$
{}|S_{(3,5^3)}| + |S_{(3,5,6,3)}| + |S_{(6,3,6)}| \ge 1 \tag{38}
$$
 
By (35), 3.14(1) and as $G$ contains no 32-cycles, it follows that
 
$$
{}|S_{(3,5^3)}| + |S_{(3,5,6,3)}| + |S_{(6,3,6)}| = 1 \tag{39}
$$
 
Three cases are possible.
 
1. Suppose
$$
{}|S_{(6,3,6)}| = 1 \tag{40}
$$
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (18), (20), (21), (28), (29), (35), (39), and (40).
 
2. Suppose
$$
{}|S_{(3,5,6,3)}| = 1 \tag{41}
$$
 
Let $c \in S_{(3,5,6,3)}$. By 3.14(1), $\hat{c}$ and $c$ are disjoint.
 
It is shown that
 
$$
{}|S_{(3)}^{7/5}| + |S_{(3,5)}| \le 2 \tag{42}
$$
 
Let $c_1 \in S_{(3)}^{7/5} \cup S_{(3,5)}$. For the correctness of (42) it suffices to show that if $g \in F(c_1)$ and $|g| = 3$ then $V(g) \cap V(\hat{c}), V(g) \cap V(c) = \emptyset$.
 
**(a)** Suppose $c_1 \in S_{(3,5)}$. By 3.4(2), $c$ and $c_1$ are disjoint. Also, $\hat{c}$ and $c_1$ are disjoint for otherwise $\hat{c} \cup c_1$ is a cluster of $f$ of type $(3,9,3,5)$ containing $c_1$; a contradiction to the definition of $\Pi_f$.
 
**(b)** If $c_1 \in S_{(3)}^{7/5}$ then by 3.4(2), $c$ and $c_1$ are disjoint, and by 2.3(6), $\hat{c}$ and $c_1$ are disjoint.
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (18), (20), (21), (28), (29), (35), (39), (41), and (42).
 
3. Suppose
$$
{}|S_{(3,5^3)}| = 1 \tag{43}
$$
 
By the same arguments as in the proof of (42), it follows that
 
$$
{}|S_{(3)}^{7/5}| + |S_{(3,5)}| \le 3 \tag{44}
$$
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (18), (20), (21), (28), (29), (35), (39), (43), and (44).
 
**Case 2.2.** Suppose
 
$$
{}|S_{(3,5)}^{8/3}| \ge 1 \tag{45}
$$
 
By 5.8(2), and as $G$ contains no 32-cycles we have
 
$$
{}|S_{(3,5)}^{8/3}| \le 2 \tag{46}
$$
 
Two cases are considered. Either $|S_{(3,5)}^{8/3}| = 2$ or $|S_{(3,5)}^{8/3}| = 1$.
 
**Case 2.2.1.** Suppose
 
$$
{}|S_{(3,5)}^{8/3}| = 2 \tag{47}
$$
 
Let $c_1, c_2 \in S_{(3,5)}^{8/3}$. By 5.8(2) and the definition of $S_{(3,5)}^{8/3}$, there exist disjoint clusters, $c_1'$ and $c_2'$, of type $(9,3,5)$ such that $F(c_1) \subseteq F(c_1')$ and $F(c_2) \subseteq F(c_2')$. Suppose that $g$ is a 3-face adjacent to $f$. By 1.3 and the definition of $\Pi_f$, $g$ and $c_i$ are disjoint, for $i = 1, 2$. As $|S_{(3,5)}^{8/3}| = 2$ and $G$ contains no 32-cycles, it follows that $g \in F(c_1) \cup F(c_2)$. As by the definition of $\Pi_f$ a face belongs to at most one cluster, then the two 3-faces in $F(c_1) \cup F(c_2)$ are the sole 3-faces adjacent to $f$. In particular we have
 
$$
\begin{aligned}
&|S_{(3)}^{3/2}|, |S_{(3)}^{7/5}|, |S_{(3)}^{4/3}|, |S_{(6,3,6)}|, |S_{(3,9,3,5^3)}|, |S_{(5,3,9,3,5^3)}|, \\
&|S_{(5^3,3,9,3,5^3)}|, |S_{(3,5,6,3)}|, |S_{(3,5^3)}| = 0
\end{aligned} \tag{48}
$$
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (17), (20), (21), (28), (47), and (48).
 
**Case 2.2.2.** Suppose
 
$$
{}|S_{(3,5)}^{8/3}| = 1 \tag{49}
$$
 
Either $|S_{(3)}^{3/2}| \ge 1$ or $|S_{(3)}^{3/2}| = 0$.
 
**Case 2.2.2.1.** Suppose
 
$$
{}|S_{(3)}^{3/2}| \ge 1 \tag{50}
$$
 
By 2.3 and as $G$ contains no 32-cycles, it is seen that
 
$$
1 \le |S_{(3)}^{3/2}| \le 2 \tag{51}
$$
 
By similar arguments as in Case (2.2.1), it follows that
 
$$
\begin{aligned}
&|S_{(6,3,6,5,3)}|, |S_{(3)}^{7/5}|, |S_{(3)}^{4/3}|, |S_{(6,3,6)}|, |S_{(3,9,3,5^3)}|, |S_{(5,3,9,3,5^3)}|, \\
&|S_{(5^3,3,9,3,5^3)}|, |S_{(3,5,6,3)}|, |S_{(3,5^3)}| = 0
\end{aligned} \tag{52}
$$
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (17), (20), (21), (28), (49), (51), and (52).
 
**Case 2.2.2.2.** Suppose
 
$$
{}|S_{(3)}^{3/2}| = 0 \tag{53}
$$
 
By similar arguments as in the cases above, it follows that
 
$$
{}|S_{(5^3,3,9,3,5^3)}| = 0, \quad |S_{(5,3,9,3,5^3)}| = 0, \quad |S_{(6,3,6,6,3)}| + |S_{(3,5,6,3)}| + |S_{(6,3,6)}| + |S_{(3,5^3)}| \le 1 \tag{54}
$$
 
$$
{}|S_{(6,3,6,5)}| + |S_{(3,5)}| \le 1, \quad |S_{(6,3,6,5,3)}| + |S_{(3,5)}| \le 1 \tag{55}
$$
 
If
 
$$
{}|S_{(3,5^3)}| = 0 \tag{56}
$$
 
the proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (17), (20), (21), (28), (49), (53), (54), (55).
 
If,
 
$$
{}|S_{(3,5^3)}| \ge 1 \tag{57}
$$
 
It is seen that,
 
$$
{}|S_{(3,5^3)}| \le 1, \quad |S_{(3)}| \le 3 \tag{58}
$$
 
The proof follows by solving the following IP.
 
$$
\text{maximize}(total(f))
$$
 
subject to: (13), (17), (20), (21), (28), (49), (53), (57), (58).
 
## 6. Further Research
 
This paper is hopefully another step towards resolving the Erdős-Gyárfás Conjecture; it might also be seen as an indication of what properties a counterexample would have to have. The next step could involve weakening one of the conditions of 1.1 (and most likely raising the upper bound on $m$); here, the authors consider how difficult it would be in each case.
 
Planarity could conceivably be replaced with projective-planarity, because the discharging process would still be feasible. (The projective plane has a positive Euler characteristic. The torus and Klein bottle both have Euler characteristic zero; using discharging on either of the latter surfaces also would require finding a face whose final charge is negative. Using a discharging argument on a surface with a negative Euler characteristic is possible—it has even been done—but it requires much more accounting than even the torus and Klein bottle cases.) However, many of the arguments in Section 2 would become more complex, because a few pairs of edges would be allowed to cross. Planarity thus seems to be the least likely of the hypotheses to weaken.
 
Replacing 3-connectivity with 2-connectivity looks more promising; the 3-connectivity of an alleged minimal counterexample was used only in a few places in Section 2. Once again, some further analysis would be required to obtain the contradictions needed to prove the lemmas in that section.
 
Allowing vertices of degree four will ruin the proof of several lemmas as well, since the fact that "two faces with a common vertex also have a common edge" was used early on as well. Vertices of higher degree should not be much more of a problem because (1) it can be assumed that no two vertices of degree greater than three are adjacent, and (2) vertices with larger degrees have negative charges, and these negative charges can be sent to a configuration that complicates the proof. It seems likely that, instead of proving that certain configurations are impossible, that it can be proven that they are possible, but there must be one or more vertices of large degree nearby.
 
---
 
## References
 
1. Paul Erdős, *Some old and new problems in various branches of combinatorics*, Discrete Math., 165 (1997), 227–231.
2. Klas Markström, *Extremal graphs for some problems on cycles in graphs*, Congr. Numer., 171 (2004), 2179–2192.
3. Stephen E. Shauger, *Results on the Erdős-Gyárfás conjecture in $K_{1,m}$-free graphs*, Proc. 29th Southeastern Int. Conf. Combinatorics, Graph Theory, and Computing (2004), 61–65.
4. Dale Daniel and Stephen E. Shauger, *A result on the Erdős-Gyárfás conjecture in planar graphs*, Proc. 29th Southeastern Int. Conf. Combinatorics, Graph Theory, and Computing (2001), 129–139.
---
 
## 7. Appendix: Properties of Clusters
 
The following tables summarize the properties of the clusters in $\mathfrak{S}_{\text{all}}$ ($M_c = \max \Omega_c$). In the first table, "vertices of $P(c)$" is the quantity written $|P(c)|$ in the paper; it equals the number of vertices of the bold path in Figures 2 and 3 for all 36 clusters.
 
### 7.1 Cluster data
 
| $t(c)$ | vertices of $P(c)$ | $\Omega_c$ | $(\operatorname{ch}_f(c), \operatorname{fr}_f(c))$, $\lvert f\rvert = 9$ | $(\operatorname{ch}_f(c), \operatorname{fr}_f(c))$, $\lvert f\rvert \ge 10$ |
|:---|---:|:---|:---|:---|
| **Figure 2 clusters, $\mathfrak{S}_S$** | | | | |
| $(3)$ | 2 | $\{0, 1\}$ | $(1, \frac{1}{2})$ | See Lemma 5.4 |
| $(5)$ | 2 | $\{0, 3\}$ | $(1, \frac{1}{2})$ | $(1, \frac{1}{2})$ |
| $(3, 5)$ | 3 | $[0, 3]$ | $(2, \frac{2}{3})$ | See Lemma 5.4 |
| $(3, 5, 3)$ | 4 | $[0, 3]$ | $(\frac{7}{3}, \frac{7}{12})$ | $(\frac{8}{3}, \frac{2}{3})$ |
| $(6, 3, 6)$ | 4 | $[0, 4] \setminus \{2\}$ | $(\frac{8}{3}, \frac{2}{3})$ | $(\frac{10}{3}, \frac{5}{6})$ |
| $(6, 3, 6, 5)$ | 5 | $[0, 6] \setminus \{2\}$ | $(4, \frac{4}{5})$ | $(4, \frac{4}{5})$ |
| $(3, 6, 6, 3)$ | 5 | $[0, 6]$ | $(3, \frac{3}{5})$ | $(\frac{11}{3}, \frac{11}{15})$ |
| $(3, 5, 6, 3)$ | 5 | $[0, 5] \setminus \{2\}$ | $(\frac{10}{3}, \frac{2}{3})$ | $(4, \frac{4}{5})$ |
| $(6, 3, 6, 6, 3)$ | 6 | $[0, 8] \setminus \{5\}$ | $(5, \frac{5}{6})$ | $(5, \frac{5}{6})$ |
| $(6, 3, 6, 5, 3)$ | 6 | $[0, 7] \setminus \{2, 5\}$ | $(\frac{16}{3}, \frac{8}{9})$ | $(\frac{16}{3}, \frac{8}{9})$ |
| $(3, 6)$ | 3 | $[0, 4] \setminus \{2\}$ | $(\frac{5}{3}, \frac{5}{9})$ | $(2, \frac{2}{3})$ |
| $(3, 6, 5)$ | 4 | $[0, 5] \setminus \{2\}$ | $(\frac{7}{3}, \frac{7}{12})$ | $(\frac{8}{3}, \frac{2}{3})$ |
| $(9, 3, 5, 3)$ | 5 | $[0, 8] \setminus \{5\}$ | $(\frac{11}{3}, \frac{11}{15})$ | $(\frac{11}{3}, \frac{11}{15})$ |
| $(3, 9, 3, 5, 3)$ | 6 | $[0, 8] \setminus \{5\}$ | $(\frac{29}{6}, \frac{29}{36})$ | $(\frac{29}{6}, \frac{29}{36})$ |
| $(3, 9, 3, 5)$ | 5 | $[0, 7] \setminus \{2, 5\}$ | $(\frac{25}{6}, \frac{5}{6})$ | $(\frac{25}{6}, \frac{5}{6})$ |
| $(5, 3, 9, 3, 5)$ | 6 | $[0, 7] \setminus \{2, 5\}$ | $(\frac{16}{3}, \frac{8}{9})$ | $(\frac{16}{3}, \frac{8}{9})$ |
| $(3, 6, 6, 3, 6, 6, 3)$ | 8 | $[0, 10]$ | $(\frac{20}{3}, \frac{5}{6})$ | $(\frac{20}{3}, \frac{5}{6})$ |
| $(3, 6, 5, 6, 3)$ | 6 | $[0, 8] \setminus \{5\}$ | $(\frac{13}{3}, \frac{13}{18})$ | $(\frac{13}{3}, \frac{13}{18})$ |
| $(9, 3, 6)$ | 4 | $[0, 7] \setminus \{2, 5\}$ | $(\frac{8}{3}, \frac{2}{3})$ | $(\frac{8}{3}, \frac{2}{3})$ |
| $(3, 9, 3, 6)$ | 5 | $[0, 7] \setminus \{2, 5\}$ | $(\frac{23}{6}, \frac{23}{30})$ | $(\frac{23}{6}, \frac{23}{30})$ |
| **Figure 3 clusters, $\mathfrak{S}_C$** | | | | |
| $(3, 5^3)$ | 3 | $[0, 4]$ | $(2, \frac{2}{3})$ | $(\frac{8}{3}, \frac{8}{9})$ |
| $(6^{656}6)$ | 3 | $\{0\}$ | $(\frac{7}{6}, \frac{7}{18})$ | $(\frac{7}{6}, \frac{7}{18})$ |
| $(6^6 5^6 6)$ | 4 | $\{0\}$ | $(2, \frac{1}{2})$ | $(2, \frac{1}{2})$ |
| $(6^{\underline{3}}6)$ | 3 | $\{0, 6\}$ | $(2, \frac{2}{3})$ | $(2, \frac{2}{3})$ |
| $(6^{\underline{3}}6, 5)$ | 4 | $\{0, 6\}$ | $(\frac{8}{3}, \frac{2}{3})$ | $(\frac{8}{3}, \frac{2}{3})$ |
| $(6^{\underline{3}}6, 5, 3)$ | 5 | $[0, 7]$ | $(4, \frac{4}{5})$ | $(4, \frac{4}{5})$ |
| $(6^{\underline{3}}6, 6, 3)$ | 5 | $[0, 8] \setminus \{2\}$ | $(\frac{11}{3}, \frac{11}{15})$ | $(\frac{11}{3}, \frac{11}{15})$ |
| $(6^{\underline{9}}6)$ | 3 | $\{0, 6\}$ | $(\frac{5}{3}, \frac{5}{9})$ | $(\frac{5}{3}, \frac{5}{9})$ |
| $(9, 3, 5^3)$ | 4 | $[0, 8] \setminus \{5\}$ | $(\frac{19}{6}, \frac{19}{24})$ | $(\frac{19}{6}, \frac{19}{24})$ |
| $(3, 9, 3, 5^3)$ | 5 | $[0, 8] \setminus \{5\}$ | $(\frac{13}{3}, \frac{13}{15})$ | $(\frac{13}{3}, \frac{13}{15})$ |
| $(5, 9, 3, 5^3)$ | 5 | $[0, 7] \setminus \{2, 5\}$ | $(\frac{23}{6}, \frac{23}{30})$ | $(\frac{23}{6}, \frac{23}{30})$ |
| $(5, 3, 9, 3, 5^3)$ | 6 | $[0, 8] \setminus \{5\}$ | $(\frac{11}{2}, \frac{11}{12})$ | $(\frac{11}{2}, \frac{11}{12})$ |
| $(5^3, 3, 9, 3, 5^3)$ | 6 | $[0, 9] \setminus \{2\}$ | $(\frac{17}{3}, \frac{17}{18})$ | $(\frac{17}{3}, \frac{17}{18})$ |
| $(9, 5^3, 3)$ | 4 | $[0, 8] \setminus \{5\}$ | $(3, \frac{3}{4})$ | $(3, \frac{3}{4})$ |
| $(3, 9, 5^3, 3)$ | 5 | $[0, 9] \setminus \{2\}$ | $(\frac{25}{6}, \frac{5}{6})$ | $(\frac{25}{6}, \frac{5}{6})$ |
| $(5^3, 3, 9, 5, 9, 3, 5^3)$ | 8 | $[0, 14]$ | $(\frac{20}{3}, \frac{5}{6})$ | $(\frac{20}{3}, \frac{5}{6})$ |
 
### 7.2 Membership in the sets
 
A check mark means that the cluster belongs to the set. $\mathfrak{S}_C^k$ lists the index $k$ of the composite set.
 
| $t(c)$ | $\mathfrak{S}_S$ | $\mathfrak{S}_C$ | $\mathfrak{S}_C^k$ | $\mathfrak{S}^9$ | $\mathfrak{S}_F$ | $\mathfrak{S}_P$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $(3)$ | ✓ | | | | ✓ | ✓ |
| $(5)$ | ✓ | | | | | |
| $(3, 5)$ | ✓ | | | | ✓ | ✓ |
| $(3, 5, 3)$ | ✓ | | | | ✓ | ✓ |
| $(6, 3, 6)$ | ✓ | | | | ✓ | ✓ |
| $(6, 3, 6, 5)$ | ✓ | | | | ✓ | ✓ |
| $(3, 6, 6, 3)$ | ✓ | | | | ✓ | ✓ |
| $(3, 5, 6, 3)$ | ✓ | | | | ✓ | ✓ |
| $(6, 3, 6, 6, 3)$ | ✓ | | | | ✓ | ✓ |
| $(6, 3, 6, 5, 3)$ | ✓ | | | | ✓ | ✓ |
| $(3, 6)$ | ✓ | | | | ✓ | |
| $(3, 6, 5)$ | ✓ | | | | ✓ | |
| $(9, 3, 5, 3)$ | ✓ | | | ✓ | ✓ | ✓ |
| $(3, 9, 3, 5, 3)$ | ✓ | | | ✓ | ✓ | ✓ |
| $(3, 9, 3, 5)$ | ✓ | | | ✓ | ✓ | ✓ |
| $(5, 3, 9, 3, 5)$ | ✓ | | | ✓ | ✓ | ✓ |
| $(3, 6, 6, 3, 6, 6, 3)$ | ✓ | | | | ✓ | ✓ |
| $(3, 6, 5, 6, 3)$ | ✓ | | | | ✓ | ✓ |
| $(9, 3, 6)$ | ✓ | | | ✓ | ✓ | ✓ |
| $(3, 9, 3, 6)$ | ✓ | | | ✓ | ✓ | ✓ |
| $(3, 5^3)$ | | ✓ | 3 | | ✓ | ✓ |
| $(6^{656}6)$ | | ✓ | 5 | | | |
| $(6^6 5^6 6)$ | | ✓ | 5 | | | |
| $(6^{\underline{3}}6)$ | | ✓ | 6 | | | |
| $(6^{\underline{3}}6, 5)$ | | ✓ | 6 | | | |
| $(6^{\underline{3}}6, 5, 3)$ | | ✓ | 6 | | ✓ | ✓ |
| $(6^{\underline{3}}6, 6, 3)$ | | ✓ | 6 | | ✓ | ✓ |
| $(6^{\underline{9}}6)$ | | ✓ | $6^\ast$ | | | |
| $(9, 3, 5^3)$ | | ✓ | 9 | ✓ | ✓ | ✓ |
| $(3, 9, 3, 5^3)$ | | ✓ | 9 | ✓ | ✓ | ✓ |
| $(5, 9, 3, 5^3)$ | | ✓ | 9 | ✓ | ✓ | ✓ |
| $(5, 3, 9, 3, 5^3)$ | | ✓ | 9 | ✓ | ✓ | ✓ |
| $(5^3, 3, 9, 3, 5^3)$ | | ✓ | 9 | ✓ | ✓ | ✓ |
| $(9, 5^3, 3)$ | | ✓ | 9 | ✓ | ✓ | ✓ |
| $(3, 9, 5^3, 3)$ | | ✓ | 9 | ✓ | ✓ | ✓ |
| $(5^3, 3, 9, 5, 9, 3, 5^3)$ | | ✓ | 9 | ✓ | ✓ | ✓ |
 
---
 
## 8. Transcriber's Addendum: Geometry of the Clusters
 
> This section is **not part of the original paper**. It records the geometry of the 36 clusters of Figures 2 and 3 in an explicit, machine-checked form, so that later computations use one source of truth.
 
### 8.1 Names used by the drawing code
 
The drawing code writes a configuration as `(f1; f2; ...)` and Figure 3 types as listed below. All other names differ from the paper's only by `;` versus `,`.
 
| drawing name | paper name $t(X)$ | status |
|:---|:---|:---|
| `(66; 65; 66)` | $(6^{656}6)$ | inferred (see below) |
| `(66566)` | $(6^6 5^6 6)$ | inferred (see below) |
| `(6; 6/3; 6)` | $(6^{\underline{3}}6)$ | notation only |
| `(6; 6/3; 6; 5)` | $(6^{\underline{3}}6, 5)$ | notation only |
| `(6; 6/3; 6; 5; 3)` | $(6^{\underline{3}}6, 5, 3)$ | notation only |
| `(6; 6/3; 6; 6; 3)` | $(6^{\underline{3}}6, 6, 3)$ | notation only |
| `(6; 9/3; 6)` | $(6^{\underline{9}}6)$ | notation only |
 
*Assignment of the two-layer names.* In the appendix table the paper gives $\lvert P\rvert = 3$ and $\operatorname{fr} = \tfrac{7}{18}$ for $(6^{656}6)$, and $\lvert P\rvert = 4$ and $\operatorname{fr} = \tfrac12$ for $(6^6 5^6 6)$. Since $\lvert P\rvert$ counts vertices, this matches the drawing `(66; 65; 66)` (3 vertices on $P$) with $(6^{656}6)$ and `(66566)` (4 vertices on $P$) with $(6^6 5^6 6)$. This is an inference from the table, not read from the original figure.
 
### 8.2 Geometric $\Omega$ against Lemma 4.1
 
For a cluster $c$ with face set $F$, the *geometric* $\Omega$ is $\{\lvert C\rvert - \lvert f\rvert\}$ over all simple cycles $C$ of $f \cup c$ obtained from $f$ by exchanging a set of faces of $c$, with $f$ long enough that cycles do not wrap around. The paper's $\Omega_c$ (Lemma 4.1) is only required to be a subset of this set. In all 36 cases the paper's $\Omega_c$ is contained in the geometric set.
It is equal for 11 clusters; the 25 clusters below have a strictly larger geometric set.
 
| $t(c)$ | $\Omega_c$ in the paper | geometric $\Omega$ | extra elements |
|:---|:---|:---|:---|
| $(6, 3, 6, 5)$ | $[0, 6] \setminus \{2\}$ | $[0, 7] \setminus \{2\}$ | 7 |
| $(3, 5, 6, 3)$ | $[0, 5] \setminus \{2\}$ | $[0, 5]$ | 2 |
| $(6, 3, 6, 6, 3)$ | $[0, 8] \setminus \{5\}$ | $[0, 8]$ | 5 |
| $(6, 3, 6, 5, 3)$ | $[0, 7] \setminus \{2, 5\}$ | $[0, 7]$ | 2, 5 |
| $(9, 3, 5, 3)$ | $[0, 8] \setminus \{5\}$ | $[0, 8]$ | 5 |
| $(3, 9, 3, 5, 3)$ | $[0, 8] \setminus \{5\}$ | $[0, 8]$ | 5 |
| $(3, 9, 3, 5)$ | $[0, 7] \setminus \{2, 5\}$ | $[0, 7]$ | 2, 5 |
| $(5, 3, 9, 3, 5)$ | $[0, 7] \setminus \{2, 5\}$ | $[0, 7]$ | 2, 5 |
| $(3, 6, 5, 6, 3)$ | $[0, 8] \setminus \{5\}$ | $[0, 8]$ | 5 |
| $(3, 9, 3, 6)$ | $[0, 7] \setminus \{2, 5\}$ | $[0, 7]$ | 2, 5 |
| $(6^{656}6)$ | $\{0\}$ | $\{0, 4, 6, \dots, 14, 16\}$ | 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16 |
| $(6^6 5^6 6)$ | $\{0\}$ | $\{0, 3, 4, 5, 7, 8, 9, 12\}$ | 3, 4, 5, 7, 8, 9, 12 |
| $(6^{\underline{3}}6)$ | $\{0, 6\}$ | $[0, 8] \setminus \{1, 2, 3\}$ | 4, 5, 7, 8 |
| $(6^{\underline{3}}6, 5)$ | $\{0, 6\}$ | $[0, 11] \setminus \{1, 2\}$ | 3, 4, 5, 7, 8, 9, 10, 11 |
| $(6^{\underline{3}}6, 5, 3)$ | $[0, 8] \setminus \{5\}$ | $[0, 11]$ | 5, 9, 10, 11 |
| $(6^{\underline{3}}6, 6, 3)$ | $[0, 9] \setminus \{2\}$ | $[0, 12] \setminus \{2\}$ | 10, 11, 12 |
| $(6^{\underline{9}}6)$ | $\{0, 6\}$ | $\{0, 4, 5, 6, 8, 10, 11\}$ | 4, 5, 8, 10, 11 |
| $(9, 3, 5^3)$ | $[0, 8] \setminus \{5\}$ | $[0, 8]$ | 5 |
| $(3, 9, 3, 5^3)$ | $[0, 8] \setminus \{5\}$ | $[0, 8]$ | 5 |
| $(5, 9, 3, 5^3)$ | $[0, 7] \setminus \{2, 5\}$ | $[0, 9]$ | 2, 5, 8, 9 |
| $(5, 3, 9, 3, 5^3)$ | $[0, 8] \setminus \{5\}$ | $[0, 8]$ | 5 |
| $(5^3, 3, 9, 3, 5^3)$ | $[0, 9] \setminus \{2\}$ | $[0, 9]$ | 2 |
| $(9, 5^3, 3)$ | $[0, 8] \setminus \{5\}$ | $[0, 9] \setminus \{5\}$ | 9 |
| $(3, 9, 5^3, 3)$ | $[0, 9] \setminus \{2\}$ | $[0, 9]$ | 2 |
| $(5^3, 3, 9, 5, 9, 3, 5^3)$ | $[0, 14]$ | $[0, 16]$ | 15, 16 |
 
The geometric set is a statement about the drawn patch. Using it in place of the paper's $\Omega_c$ would strengthen the bounds, but it needs the same soundness argument as Lemma 4.1 and is **not** used in the paper.
 
### 8.3 Face lists
 
Each cluster is given as the list of its inner faces; $f$ and the outer face are not listed. Vertices are numbered 0, 1, ... from left to right and bottom to top. `P` is the bold base path from left to right. A line `k: v1 v2 ...` is a face of size $k$ with its vertices in cyclic order. Two faces share an edge exactly when they contain two consecutive vertices in common.
 
Figure 2 was drawn from the chain rules (triangle apexes coincide; a middle triangle forces its neighbours to share one roof vertex), Figure 3 from hand-placed coordinates. Both satisfy: $V - E + F = 1$, every vertex has degree at most 3, face sizes equal the labels, and the counts of §3 hold.
 
**Figure 2**
 
```text
(3)   V=3  E=3
  P: 0 2
  3: 0 2 1
 
(3, 5)   V=6  E=7
  P: 0 1 4
  3: 0 1 2
  5: 1 4 5 3 2
 
(5)   V=5  E=5
  P: 0 3
  5: 0 3 4 2 1
 
(3, 5, 3)   V=7  E=9
  P: 0 1 4 6
  3: 0 1 2
  3: 4 6 5
  5: 1 4 5 3 2
 
(6, 3, 6)   V=10  E=12
  P: 0 3 6 8
  3: 3 6 4
  6: 0 3 4 5 2 1
  6: 6 8 9 7 5 4
 
(6, 3, 6, 5)   V=13  E=16
  P: 0 3 6 8 11
  3: 3 6 4
  5: 8 11 12 10 9
  6: 0 3 4 5 2 1
  6: 6 8 9 7 5 4
 
(3, 6, 6, 3)   V=12  E=15
  P: 0 1 5 9 11
  3: 0 1 2
  3: 9 11 10
  6: 1 5 6 4 3 2
  6: 5 9 10 8 7 6
 
(3, 5, 6, 3)   V=11  E=14
  P: 0 1 4 8 10
  3: 0 1 2
  3: 8 10 9
  5: 1 4 5 3 2
  6: 4 8 9 7 6 5
 
(6, 3, 6, 6, 3)   V=15  E=19
  P: 0 3 6 8 12 14
  3: 3 6 4
  3: 12 14 13
  6: 0 3 4 5 2 1
  6: 6 8 9 7 5 4
  6: 8 12 13 11 10 9
 
(6, 3, 6, 5, 3)   V=14  E=18
  P: 0 3 6 8 11 13
  3: 3 6 4
  3: 11 13 12
  5: 8 11 12 10 9
  6: 0 3 4 5 2 1
  6: 6 8 9 7 5 4
 
(3, 6)   V=7  E=8
  P: 0 1 5
  3: 0 1 2
  6: 1 5 6 4 3 2
 
(3, 6, 5)   V=10  E=12
  P: 0 1 5 8
  3: 0 1 2
  5: 5 8 9 7 6
  6: 1 5 6 4 3 2
 
(9, 3, 5, 3)   V=13  E=16
  P: 0 5 9 10 12
  3: 5 9 7
  3: 10 12 11
  5: 9 10 11 8 7
  9: 0 5 7 8 6 4 3 2 1
 
(3, 9, 3, 5, 3)   V=14  E=18
  P: 0 1 6 10 11 13
  3: 0 1 2
  3: 6 10 8
  3: 11 13 12
  5: 10 11 12 9 8
  9: 1 6 8 9 7 5 4 3 2
 
(3, 9, 3, 5)   V=13  E=16
  P: 0 1 6 10 11
  3: 0 1 2
  3: 6 10 8
  5: 10 11 12 9 8
  9: 1 6 8 9 7 5 4 3 2
 
(5, 3, 9, 3, 5)   V=15  E=19
  P: 0 2 5 9 12 13
  3: 2 5 3
  3: 9 12 10
  5: 0 2 3 4 1
  5: 12 13 14 11 10
  9: 5 9 10 11 8 7 6 4 3
 
(3, 6, 6, 3, 6, 6, 3)   V=20  E=26
  P: 0 1 5 8 11 13 17 19
  3: 0 1 2
  3: 8 11 9
  3: 17 19 18
  6: 1 5 6 4 3 2
  6: 5 8 9 10 7 6
  6: 11 13 14 12 10 9
  6: 13 17 18 16 15 14
 
(3, 6, 5, 6, 3)   V=15  E=19
  P: 0 1 5 8 12 14
  3: 0 1 2
  3: 12 14 13
  5: 5 8 9 7 6
  6: 1 5 6 4 3 2
  6: 8 12 13 11 10 9
 
(9, 3, 6)   V=13  E=15
  P: 0 5 9 11
  3: 5 9 7
  6: 9 11 12 10 8 7
  9: 0 5 7 8 6 4 3 2 1
 
(3, 9, 3, 6)   V=14  E=17
  P: 0 1 6 10 12
  3: 0 1 2
  3: 6 10 8
  6: 10 12 13 11 9 8
  9: 1 6 8 9 7 5 4 3 2
```
 
**Figure 3 (paper names; backslashes omitted)**
 
```text
(3, 5^3)   V=7  E=9
  P: 0 2 4
  3: 0 2 1
  3: 3 5 6
  5: 2 4 5 3 1
 
(6^{656}6)   V=20  E=25
  P: 0 9 15
  5: 5 10 12 13 6
  6: 0 9 10 5 2 1
  6: 3 2 5 6 7 4
  6: 7 6 13 14 11 8
  6: 9 15 16 17 12 10
  6: 17 18 19 14 13 12
 
(6^6 5^6 6)   V=18  E=22
  P: 0 5 10 15
  5: 5 10 11 8 6
  6: 0 5 6 3 2 1
  6: 3 6 8 9 7 4
  6: 10 15 16 17 13 11
  6: 11 13 14 12 9 8
 
(6^_3_6)   V=12  E=15
  P: 0 5 10
  3: 4 6 7
  6: 0 5 6 4 2 1
  6: 2 4 7 8 9 3
  6: 5 10 11 8 7 6
 
(6^_3_6, 5)   V=15  E=19
  P: 0 5 10 12
  3: 4 6 7
  5: 11 10 12 13 14
  6: 0 5 6 4 2 1
  6: 2 4 7 8 9 3
  6: 5 10 11 8 7 6
 
(6^_3_6, 5, 3)   V=16  E=21
  P: 0 5 10 12 15
  3: 4 6 7
  3: 12 15 13
  5: 11 10 12 13 14
  6: 0 5 6 4 2 1
  6: 2 4 7 8 9 3
  6: 5 10 11 8 7 6
 
(6^_3_6, 6, 3)   V=17  E=22
  P: 0 5 10 13 16
  3: 4 6 7
  3: 13 16 14
  6: 0 5 6 4 2 1
  6: 2 4 7 8 9 3
  6: 5 10 11 8 7 6
  6: 11 10 13 14 15 12
 
(6^_9_6)   V=15  E=18
  P: 0 6 13
  3: 5 7 9
  6: 0 6 7 5 2 1
  6: 6 13 14 11 9 7
  9: 2 5 9 11 12 10 8 4 3
 
(9, 3, 5^3)   V=12  E=15
  P: 0 5 7 9
  3: 5 7 6
  3: 8 10 11
  5: 7 9 10 8 6
  9: 0 5 6 8 11 4 3 2 1
 
(3, 9, 3, 5^3)   V=13  E=17
  P: 0 1 6 8 10
  3: 0 1 2
  3: 6 8 7
  3: 9 11 12
  5: 8 10 11 9 7
  9: 1 6 7 9 12 5 4 3 2
 
(5, 9, 3, 5^3)   V=15  E=19
  P: 0 3 8 10 12
  3: 8 10 9
  3: 11 13 14
  5: 0 3 4 2 1
  5: 10 12 13 11 9
  9: 3 8 9 11 14 7 6 5 4
 
(5, 3, 9, 3, 5^3)   V=15  E=20
  P: 0 2 3 8 10 12
  3: 2 3 4
  3: 8 10 9
  3: 11 13 14
  5: 0 2 4 5 1
  5: 10 12 13 11 9
  9: 3 8 9 11 14 7 6 5 4
 
(5^3, 3, 9, 3, 5^3)   V=15  E=21
  P: 0 2 3 8 10 12
  3: 1 5 6
  3: 2 3 4
  3: 8 10 9
  3: 11 13 14
  5: 0 2 4 5 1
  5: 10 12 13 11 9
  9: 3 8 9 11 14 7 6 5 4
 
(9, 5^3, 3)   V=13  E=16
  P: 0 6 10 12
  3: 8 7 9
  3: 10 12 11
  5: 6 10 11 9 7
  9: 0 6 7 8 5 4 3 2 1
 
(3, 9, 5^3, 3)   V=14  E=18
  P: 0 1 7 11 13
  3: 0 1 2
  3: 9 8 10
  3: 11 13 12
  5: 7 11 12 10 8
  9: 1 7 8 9 6 5 4 3 2
 
(5^3, 3, 9, 5, 9, 3, 5^3)   V=25  E=33
  P: 0 4 6 8 13 18 20 22
  3: 2 1 3
  3: 4 6 5
  3: 18 20 19
  3: 21 23 24
  5: 0 4 5 3 1
  5: 8 13 14 12 9
  5: 20 22 23 21 19
  9: 6 8 9 10 11 7 2 3 5
  9: 13 18 19 21 24 17 16 15 14
```
 
*Source:* `fig2_table.py` and `fig3_table.py` (generated tables, checks and face lists).
 
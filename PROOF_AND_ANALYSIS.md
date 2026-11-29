# Problem 6: Strong & Regular Gorsky–Kuske Conjectures on Cycle-Conformal Braces (`arXiv:2602.07331`)

**TL;DR.** A finite simple balanced bipartite graph on $2n\ge4$ vertices is a cycle-conformal brace exactly when it is $K_{n,n}$. This proves Gorsky and Kuske's Conjectures 1.4 and 1.5. The Lean proof of necessity uses two consequences of published Watkins–Mesner theorems. The converse, the individual-cycle Hall test, and the exact matching and cycle lengths for a deleted rectangle use only standard Lean axioms. The paper also gives a tight-cut characterization, a polynomial-time recognition algorithm for bipartite graphs, and a linear-time obstruction for braces of minimum degree three. [Preprint](preprint/gorsky_kuske_braces.pdf) · [Lean project](lean/GorskyKuske.lean) · [Original conjectures](https://arxiv.org/html/2602.07331v1)

## Results and verification scope

| Claim | Status | Scope / Exact Statement |
|---|---|---|
| **Strong Gorsky–Kuske Conjecture (`Conjecture 1.5`)** | `PROVED` (Lean 4 with WM1 and WM2) | Every cycle-conformal brace $G = (A, B)$ on $2n \ge 4$ vertices is complete bipartite $K_{n,n}$ (`theorem_strong_gorsky_kuske_full`). The converse in `cycle_conformal_brace_iff_complete` uses only Lean's standard axioms. The preprint can also finish with WM1 and Gorsky–Kuske's Theorem 1.3. |
| **Regular Gorsky–Kuske Conjecture (`Conjecture 1.4`)** | `PROVED` (Lean 4 with WM1 and WM2) | For every integer $\ell \ge 2$, $K_{\ell,\ell}$ is the unique $\ell$-regular cycle-conformal brace. The Lean declaration `theorem_gorsky_kuske_all_regular` derives completeness and $n = \ell$ from the strong conjecture. |
| **Sharp Non-Regular Connectivity (`theorem_nonregular_kappa_ge_minDeg`)** | `PROVED` (Lean~4, Lean core only) | Every cycle-conformal brace (not assumed regular) with $\delta(G) \ge 4$ satisfies $\kappa(G) = \delta(G)$ whenever $G \neq K_{n,n}$ (strengthening `theorem_nonregular_high_connectivity` by eliminating one-sided $(\delta - 1)$-cuts too). |
| **Dirac Cyclability: Constructive Bipartite Special Case (`dirac_independent_set_B_cycle`)** | `PROVED` (Lean~4, Lean core only) | Elementary constructive proof & Lean formalization of the bipartite independent-set special case of Dirac's cyclability theorem (1960, Theorem 9): every $m$-element $Q \subseteq U \cap B$ in an $m$-connected $G[U]$ ($m \ge 2$) lies on a simple cycle in $G[U]$. Combines with WM1 at $\kappa(G - v) = \delta - 1$ to prove `theorem_strong_gorsky_kuske_minDeg_ge_four`. |
| **Internal $4$-Connectivity (Thomas–Whalen) & Degree-3 Propagation (`theorem_deg3_implies_cubic`)** | `PROVED` (Lean~4, Lean core only) | Every $3$-cut $W$ in a brace ($n \ge 4$) is one-sided with a singleton side (`theorem_brace_three_cut_trivial_A`, Thomas–Whalen 2016), forcing every cycle-conformal brace with a degree-$3$ vertex to be cubic via $2$-fan rerouting (`fan_reroute_cycle_full`). |
| **Independent Cubic Resolution (`theorem_cubic_brace_zeta_ge_three`) & Linear-Time Obstruction** | `PROVED` (Lean~4 + WM2 only; algorithmic corollary informal) | Every cubic brace on $2n \ge 8$ vertices has $\zeta(G - v) \ge 3$ (eliminating Watkins–Mesner Theorem~2 Types~I–III via Plummer $+2$ and a Single-Span Closure Cut), forcing every cubic cycle-conformal brace to be $K_{3,3}$. Combined with Fleischner–Woeginger (1992), yields an $O(|V|+|E|)$ nonconformal-cycle algorithm for cubic braces $G \not\cong K_{3,3}$ (not formalized in Lean). |
| **Plummer Lifting & Watkins–Mader–Hamidoune Atoms** | `PROVED` (Lean~4, Lean core only) | Plummer $+m$ expansion (formalized over $n \ge 2m - 1$) yields connectivity lifting ($\delta \ge 2m \implies \kappa \ge 2m$; $\delta \ge 3 \implies \kappa \ge 3$ for $n \ge 3$); closed pieces / atoms satisfy $|C_1| \ge k + 2$, $+1$ boundary expansion, and $\kappa(G - v) = k$. |
| **Constructive Menger, Sharp Partition Lemma ($k + 2b$) & Cut Routing** | `PROVED` (Lean~4, Lean core only) | Constructive finite Menger (`menger_AB`, `menger_two_paths_of_nonadj`, `menger_fan`, `fan_reroute_cycle_full`; Göring 2000); sharp general degree-constrained partition lemma at $d_G(w) \ge k + 2b$ and sharpness at $k + 2b - 1$ (`Extensions.lean`, Lovász / Borodin–Kostochka / Schweser–Stiebitz family); $k$-cut path extension; two-side gluing; regular low-connectivity elimination (`theorem_kappa_lt_deg_impossible`). |
| **General Cut Identities & Auxiliary Regular Bounds (`CutBounds.lean`)** | `PROVED` (Lean~4; WM1 for atom cyclability) | Non-vacuous Cut-Crossing ($2(|V(C) \cap T| - |V(C) \cap S|) = |E(C) \cap E(T, A\setminus S)|$) and Cut-Balance (`theorem_6_6_exact_cut_balance_id` / `theorem_6_6_exact_cut_balance`) for arbitrary bipartite graphs; auxiliary regular bounds $i_G(T) \le k - 1$ and $\zeta(G - v) \ge k + 1$ ($v \in C_1$). |
| **Optimal Universal Cycle-Length Cutoff $2n - 2$ (`K_{n,n} - ab`, `Extensions.lean`)** | `PROVED` (Lean~4, Lean core only) | For every $n \ge 4$, $K_{n,n} - ab$ is a brace in which every simple cycle of length $\le 2n - 4$ is conformal while a simple $(2n - 2)$-cycle is nonconformal (`kn_minus_edge_*`), establishing $2n - 2$ as the exact optimal universal cutoff certifying cycle-conformality even under the brace promise. Even cycles $C_{2n}$ ($n \ge 3$) show $2$-extendability cannot be weakened to $1$-extendability. |
| Degree-three deletion and a witness | Lean, WM2 for the equivalence | In a brace on at least eight vertices, deleting a degree-three vertex $v$ leaves a missed triple exactly when its neighbours have degree three and share a neighbour other than $v$. Uniqueness of the possible missed triple, $N(v)$, is proved in Lean using only core axioms. For a root of any degree the paper gives two exact configurations, one realized for the first time at degree five. A linear-time algorithm finds a nonconformal cycle in every noncomplete brace of minimum degree three. |
| Hall test for a specified cycle | Lean core | The upper bound on crossings for every left set is equivalent to a perfect matching of the individual cycle complement in every balanced bipartite graph. |
| Matching deficits for $K_{n,n}-E(X,Y)$ | Lean core | With $|X|=s, |Y|=t,\ h=n-s-t\ge2$, the shortest cycle with at least $j$ unmatched vertices per shore has length $2(h+j)$ for $1\le j\le\min(s,t)$. The first isolating cycle has length $2(n-\max(s,t))$. |
| Gluing across a tight cut | Paper proof | Matching-covered graphs admit an exact criterion for even-cycle conformality across one tight cut. In bipartite graphs it gives a decomposition test and a deterministic polynomial-time recognition algorithm. |
| **Finite Witness & Property Suite (`verify_gorsky_kuske.py`)** | `EXPLORATORY COMPUTATION` (not proof) | Python sanity checks (`verify_gorsky_kuske.py`, `[1/15]`–`[15/15]`) covering braces up to $n = 5$, extremal witnesses, sharp $k + 2b$ general partition local-improvement & sharpness, $K_{n,n} - ab$ ($n = 4, 5, 6$), $C_{2n}$, cubic braces, internal $4$-connectivity, and independent-set routing. Formal proofs are in [`lean/`](lean/) and [`preprint/gorsky_kuske_braces.pdf`](preprint/gorsky_kuske_braces.pdf). |

---

## 1. Parent Problem & Background

In matching theory (Lovász–Plummer), a connected bipartite graph $G = (A, B)$ with $|A| = |B| = n \ge 2$ is a **brace** if $G = K_{2,2}$ or every matching of size $2$ extends to a perfect matching ($2$-extendable). A cycle $C \subseteq G$ is **conformal** if $G - V(C)$ has a perfect matching, and $G$ is **cycle-conformal** if every even cycle (for bipartite $G$, every cycle) is conformal.

In February 2026, **Maximilian Gorsky and Clemens Kuske** (*"On non-planar, cycle-conformal graphs"*, `arXiv:2602.07331`) proved that $K_{3,3}$ is the unique cubic ($\ell = 3$) cycle-conformal brace (Theorem 1.3), and posed both the regular conjecture and its full non-regular strengthening:

> **Conjecture 1.4 (Gorsky–Kuske, 2026).** *For each integer $\ell \ge 2$, the only $\ell$-regular, cycle-conformal brace is $K_{\ell,\ell}$.*
>
> **Conjecture 1.5 (Strong Gorsky–Kuske Conjecture, 2026).** *Each cycle-conformal brace is complete bipartite ($K_{n,n}$).*

The proof gives a complete-bipartite-or-cubic dichotomy using Watkins–Mesner Theorem 1. Gorsky and Kuske's cubic-brace Theorem 1.3 then finishes the paper argument. The Lean project supplies its own cubic proof using Watkins–Mesner Theorem 2. Kothari announced a cubic splice characterization in 2022. Maurya's 2026 poster, reporting joint work with Diwan and Kothari, announced that every prescribed vertex in a cubic brace of order at least eight has its neighbourhood on a common cycle after its deletion. The preprint gives references and distinguishes these cubic results from the case of irregular braces.

---

## 2. Structural Infrastructure: Connectivity Lifting & Atom Boost

### Lemma 6.0 (Plummer's $+m$ Expansion Criterion, Self-Contained Proof)
*A connected $m$-extendable bipartite graph $G = (A, B)$ with $|A| = |B| = n \ge m + 1$ satisfies $|N_G(S)| \ge |S| + m$ for every $S \subseteq A$ with $1 \le |S| \le n - m$.*

#### Proof
For the full range use downward inheritance of extendability (Plummer, 1980, Theorem 2.2). The elementary version used in Lean applies for $n\ge2m-1$, which includes every use in the classification.

Base $m = 1$: since $G$ has a perfect matching, $|N_G(S)| \ge |S|$. If $|N_G(S)| = |S|$ for $1 \le |S| \le n - 1$, connectedness gives an edge $e = (a_1, b_1) \in E(A \setminus S, N_G(S))$; in $G - \{a_1, b_1\}$, $|N(S)| = |S| - 1 < |S|$, so $e$ extends to no perfect matching, contradicting $1$-extendability. Symmetrically $|N_G(U)| \ge |U| + 1$ for $1 \le |U| \le n - 1$ when $U \subseteq B$.

Step $m \ge 2$: first observe that for **every** edge $e = (a_1, b_1)$, $G_1 := G - \{a_1, b_1\}$ is connected. Indeed, if $G_1$ has components $H_1, \dots, H_t$ ($t \ge 2$), each $H_i$ is balanced ($|H_i \cap A| = |H_i \cap B|$ since $G_1$ has a PM). Because $1 \le |H_i \cap A| \le n - 2$ and $G$ is $1$-extendable, $|N_G(H_i \cap A)| \ge |H_i \cap A| + 1$, forcing $b_1 \in N_G(H_i \cap A)$ for every $i$, and symmetrically $a_1 \in N_G(H_j \cap B)$ for every $j$. Choosing $x \in N_G(b_1) \cap H_1 \cap A$ and $y \in N_G(a_1) \cap H_2 \cap B$ gives a $2$-matching $\{(x, b_1), (a_1, y)\}$ whose deletion isolates $H_1 \setminus \{x\}$ with $|H_1 \cap A| - 1 < |H_1 \cap B|$, impossible since $m \ge 2$.

Now if $1 \le |S| \le n - m$ had $|N_G(S)| \le |S| + m - 1$, connectedness gives an edge $(a_1, b_1) \in E(A \setminus S, N_G(S))$. Then $G_1 = G - \{a_1, b_1\}$ is connected, $(m-1)$-extendable, and has $n - 1 \ge (m-1) + 1$ vertices per side, so by the induction hypothesis $|N_{G_1}(S)| \ge |S| + m - 1$, hence $|N_G(S)| \ge |N_{G_1}(S)| + 1 \ge |S| + m$, a contradiction. $\blacksquare$

### Theorem 6.1 (`PROVED`, Brace Connectivity Lifting)
*Every connected $m$-extendable bipartite graph $G = (A, B)$ with $|A| = |B| = n \ge m + 1$ and $\delta(G) \ge 2m$ is **$2m$-connected** ($\kappa(G) \ge 2m$). In particular, every brace ($m = 2$) with $\delta(G) \ge 4$ has **$\kappa(G) \ge 4$**.*

#### Proof
Note $\delta(G) \ge 2m \implies n \ge 2m \ge m + 1$. Suppose for contradiction that $T = T_A \sqcup T_B$ ($T_A \subseteq A, T_B \subseteq B$) is a separating set of $G$ with $|T| = t_A + t_B \le 2m - 1$. By bipartiteness symmetry assume $t_A \ge t_B$, so $t_B \le m - 1$. Let $C_1, \dots, C_r$ ($r \ge 2$) be the connected components of $G - T$, and set $a_i := |C_i \cap A|$, $b_i := |C_i \cap B|$.

1. **Nonemptiness & lower bound on $b_i$:** For every $i$, $a_i \ge 1$ (otherwise any $y \in C_i \cap B$ has $N_G(y) \subseteq T_A$, contradicting $t_A \le 2m - 1 < \delta(G)$). Picking $x \in C_i \cap A$ gives $b_i + t_B \ge |N_G(x)| \ge 2m$, so $b_i \ge 2m - t_B \ge m + 1$ for every $1 \le i \le r$.
2. **Upper bound $a_i \le n - m$:** Since $b_s \ge m + 1$ for all $s$ and $r \ge 2$, every component $C_j$ satisfies $b_j \le n - b_i - t_B \le n - (m + 1) < n - m$ (for any $i \neq j$). If some $C_i$ had $a_i \ge n - m + 1$, then picking $j \neq i$ gives $a_j \le n - a_i \le m - 1$, whereas Lemma 6.0 applied to $C_j \cap B \subseteq B$ ($1 \le b_j \le n - m$) yields $a_j + t_A \ge |N_G(C_j \cap B)| \ge b_j + m$, hence
   $$a_j \ge b_j + m - t_A \ge (2m - t_B) + m - t_A = 3m - (t_A + t_B) \ge m + 1,$$
   contradicting $a_j \le m - 1$.
3. **Summation contradiction:** Thus $1 \le a_i \le n - m$ for every $i = 1, \dots, r$. Lemma 6.0 applied to each $C_i \cap A$ gives $b_i + t_B \ge |N_G(C_i \cap A)| \ge a_i + m$, so $b_i - a_i \ge m - t_B$. Summing over $i = 1, \dots, r$ ($r \ge 2$) and using $|A| = |B| = n$ gives
   $$t_A - t_B = (n - \sum_{i=1}^r a_i) - (n - \sum_{i=1}^r b_i) = \sum_{i=1}^r (b_i - a_i) \ge r(m - t_B) \ge 2(m - t_B),$$
   which rearranges to $t_A + t_B \ge 2m$, contradicting $|T| \le 2m - 1$. $\blacksquare$

### Lemma 6.2 (`PROVED`, Neighborhood Non-Cyclability)
*If $G$ is a cycle-conformal bipartite graph and $v \in V(G)$, then no cycle in $G - v$ contains all vertices of $N_G(v)$.*

#### Proof
If a cycle $C \subseteq G - v$ satisfies $N_G(v) \subseteq V(C)$, then $v$ is an isolated vertex in $G - V(C)$, so $G - V(C)$ has no perfect matching, contradicting cycle-conformality. $\blacksquare$

### Theorem 6.3 (`PROVED`, Bipartite Specialization of Watkins–Mader–Hamidoune Atom Theory)
> **Prior-Art Note**: Atoms, atom disjointness, and atom-deletion connectivity preservation are classical theorems of **M. E. Watkins** (*J. Combin. Theory* 8, 1970, 23–29), **W. Mader** (*Arch. Math.* 22, 1971, 333–336), and **Y. O. Hamidoune** (*Discrete Math.* 32, 1980, 257–262; *JCTB* 30, 1981). Theorem 6.3 specializes those classical results to $\ell$-regular bipartite graphs, where bipartiteness supplies the sharper lower bound $|C_1| \ge 2\ell - k > k$; no novelty is claimed for the general atom machinery.

*Let $G = (A, B)$ be a connected $\ell$-regular bipartite graph with $1 \le k = \kappa(G) \le \ell - 1$, and let $C_1$ be an **atom** of $G$ (a connected component of minimum cardinality among all components of $G - T$ over all minimum separating sets $T$ of size $k$).* Then:
1. *$|C_1| \ge 2\ell - k > k$.*
2. ***(Atom Disjointness)*** *No $k$-cut $S$ of $G$ intersects $C_1$.*
3. ***(Atom Deletion Connectivity Boost)*** *For every $v \in C_1$, $\kappa(G - v) = k$.*

#### Proof
**(1)** Let $T = N_G(C_1)$ ($|T| = k$). Pick any $u \in C_1$. Since $\deg_G(u) = \ell > k = |T|$, $u$ has at least one neighbor $w \in C_1$. Because $G$ is bipartite, $(u, w)$ crosses parts (say $u \in A, w \in B$), so $N_G(u) \cap T \subseteq T \cap B$ and $N_G(w) \cap T \subseteq T \cap A$ are disjoint. Moreover $N_G(u) \cap C_1$ and $N_G(w) \cap C_1$ are disjoint because $G$ is triangle-free. Hence $(N_G(u) \cup N_G(w)) \subseteq C_1 \cup T$ has size $2\ell$, yielding $|C_1| \ge 2\ell - |T| = 2\ell - k > k$ (since $k \le \ell - 1$).
More generally, the same argument shows that **every** connected component $K$ of $G - U$ for **any** cut $U$ of size $k$ satisfies $|K| \ge 2\ell - k > k$.

**(2)** Suppose for contradiction that a $k$-cut $S$ intersects $C_1$, so $S_1 := S \cap C_1 \neq \emptyset$. Write $T = N_G(C_1)$ ($|T| = k$) and $C_2 := V(G) \setminus (C_1 \cup T)$, and split $V(G) \setminus S = A_1 \sqcup A_2$ where $A_1, A_2$ are nonempty unions of components of $G - S$ with no edges between them. Define $T_1 = T \cap A_1, T_2 = T \cap A_2, T_0 = T \cap S, S_2 = S \cap C_2$, and
$$U_{11} = T_1 \cup T_0 \cup S_1, \quad U_{22} = T_2 \cup T_0 \cup S_2, \qquad U_{12} = T_2 \cup T_0 \cup S_1, \quad U_{21} = T_1 \cup T_0 \cup S_2.$$
Observe $|U_{11}| + |U_{22}| = |U_{12}| + |U_{21}| = |T| + |S| = 2k$. Since $|C_1| > k = |S|$ and $|C_2| \ge |C_1| > k$, each $C_i$ meets at least one of $A_1, A_2$. If $C_1 \cap A_1 \neq \emptyset$ and $C_2 \cap A_2 \neq \emptyset$ (similarly for $(1,2)$ and $(2,1)$), then $U_{11}$ separates $C_1 \cap A_1$ from $C_2 \cap A_2$ and $U_{22}$ separates $C_2 \cap A_2$ from $C_1 \cap A_1$, forcing $|U_{11}| \ge k$ and $|U_{22}| \ge k$, hence $|U_{11}| = k$. Yet $C_1 \cap A_1 \subseteq C_1 \setminus S_1 \subsetneq C_1$ (since $S_1 \neq \emptyset$), yielding a cut $U_{11}$ of size $k$ with a component strictly smaller than $|C_1|$, contradicting atom minimality! Otherwise, up to relabeling $A_1 \leftrightarrow A_2$, $C_1 \cap A_2 = C_2 \cap A_2 = \emptyset$, forcing $A_2 \subseteq T$, impossible because $A_2$ contains a component of $G - S$ of size $\ge 2\ell - k > k = |T|$.

**(3)** Fix $v \in C_1$. Since $|C_1| \ge 2\ell - k > k \ge 1$ and $v \notin T$, $T$ separates $C_1 \setminus \{v\} \neq \emptyset$ from $C_2 \neq \emptyset$ in $G - v$, so $\kappa(G - v) \le k$. Conversely, if $G - v$ had a cut $U$ with $|U| \le k - 1$, then $U \cup \{v\}$ would be a cut of $G$ of size $\le k$ (hence a $k$-cut) intersecting $C_1$ at $v$, contradicting (2). Thus $\kappa(G - v) = k$. $\blacksquare$

---

## 3. Parity-Swap Cycle Obstruction & Complete Proof for $\kappa(G) \ge \ell - 1$

### Lemma 6.4 (`PROVED`, Parity-Swap Cycle Obstruction)
*Let $G = (A, B)$ be a bipartite graph and $W = W_A \sqcup W_B \subseteq V(G)$ with $|W_A| \ge 2$ and $|W_B| \ge 2$. Suppose $D_1, \dots, D_k$ ($k := |W|$) are pairwise disjoint connected subgraphs of $G - W$ such that:*
1. *Every vertex of $W$ has at least one neighbor in every $D_j$ ($1 \le j \le k$);*
2. *$D_1$ is balanced ($|D_1 \cap A| = |D_1 \cap B|$) and sends no edges outside $D_1 \cup W$ (i.e., $N_G(D_1) \subseteq W$).*

*Then $G$ contains an even simple cycle $C \supseteq W$ such that $D_1 \setminus V(C)$ is a union of connected components of $G - V(C)$ with $|(D_1 \setminus V(C)) \cap A| - |(D_1 \setminus V(C)) \cap B| = +1$. Hence $G - V(C)$ has no perfect matching and $G$ is not cycle-conformal.*

#### Proof
Order $W = (z_1, z_2, \dots, z_k)$ with $z_1, z_2 \in W_A$. For each $j = 1, \dots, k$ (indices mod $k$), both $z_j$ and $z_{j+1}$ have neighbors in the connected subgraph $D_j$, so choose a shortest $z_j$–$z_{j+1}$ path $P_j$ whose internal vertices all lie in $D_j$. Concatenating $P_1, \dots, P_k$ forms a simple cycle $C$ containing all of $W$. Because $W \subseteq V(C)$ and $N_G(D_1) \subseteq W$, the remnant $D_1' := D_1 \setminus V(C) = D_1 \setminus V(P_1)$ has no edges to $V(G) \setminus (V(C) \cup D_1')$.

Since $P_1$ is a path in the bipartite graph $G$ with **both** endpoints $z_1, z_2 \in A$, $P_1$ has even length $2r \ge 2$ and alternates $A, B, A, \dots, B, A$; hence its internal vertices $V(P_1) \setminus \{z_1, z_2\}$ comprise $r - 1$ vertices in $A$ and $r$ vertices in $B$. Because $|D_1 \cap A| = |D_1 \cap B|$,

$$|D_1' \cap A| - |D_1' \cap B| = \bigl(|D_1 \cap A| - (r - 1)\bigr) - \bigl(|D_1 \cap B| - r\bigr) = +1.$$

Since $D_1'$ is isolated from the rest of $G - V(C)$ and has odd cardinality ($+1$ excess in $A$), $G - V(C)$ has no perfect matching. $\blacksquare$

### Theorem 6.5 (`PROVED`, Complete Resolution for $\kappa(G) \ge \ell - 1$, $\ell = 4$, and $\ell = 5$)
*Let $\ell \ge 4$ and let $G = (A, B)$ be an $\ell$-regular cycle-conformal brace. If $\kappa(G) \ge \ell - 1$, then $G = K_{\ell,\ell}$. In particular:*
- ***(Corollary 6.5a)*** *For $\ell = 4$, the only $4$-regular cycle-conformal brace is $K_{4,4}$.*
- ***(Corollary 6.5b)*** *For $\ell = 5$, the only $5$-regular cycle-conformal brace is $K_{5,5}$.*

#### Proof
Assume $G \neq K_{\ell,\ell}$, so $|A| = |B| = n \ge \ell + 1$ and $\kappa(G) \le \ell$. By assumption $\kappa(G) \in \{\ell - 1, \ell\}$. Also, for **every** vertex $v \in V(G)$ in any $\ell$-regular cycle-conformal graph, setting $H := G - v$, Dirac's theorem (1960) forces $\kappa(H) \le \ell - 1$ (otherwise $|N_G(v)| = \ell \le \kappa(H)$ would lie on a cycle of $H$, contradicting Lemma 6.2).

#### Case 1: $\kappa(G) = \ell$ ($\ell \ge 4$).
Pick any $v \in A$ and let $H := G - v$. Then $\kappa(H) \ge \kappa(G) - 1 = \ell - 1$, and by Dirac + Lemma 6.2 above, $\kappa(H) = \ell - 1 \ge 3$. Since $N_G(v) \subseteq V(H)$ has size $\ell = \kappa(H) + 1$ and lies on no cycle of $H$ (Lemma 6.2), **Watkins–Mesner (1967, Theorem 1)** produces a separating set $S \subset V(H)$ of size $|S| = \ell - 1$ such that $H - S$ has $r \ge (\ell - 1) + 1 = \ell$ connected components $D_1, \dots, D_r$.

Set $W := S \cup \{v\}$, so $|W| = \ell$, $w_A := |W \cap A| \ge 1$ (as $v \in W$), $w_B := |W \cap B| = \ell - w_A \le \ell - 1$, and $G - W = H - S$ has components $D_1, \dots, D_r$ ($r \ge \ell$). Because $|W| = \ell = \kappa(G)$, every vertex $w \in W$ sends at least $1$ edge into every component $D_j$. Since $\deg_G(w) = \ell$ and $r \ge \ell$, this forces:
- $r = \ell$ exactly;
- Every $w \in W$ sends **exact $1$ edge** into each $D_j$ ($1 \le j \le \ell$) and $0$ edges into $W$.

Counting edges inside $D_j$ ($a_j = |D_j \cap A|, b_j = |D_j \cap B|$) gives $\ell a_j = e(D_j) + w_B$ and $\ell b_j = e(D_j) + w_A$, hence

$$\ell(a_j - b_j) = w_B - w_A \in [-\ell, \ell - 2] \qquad (1 \le j \le \ell),$$

because $w_B = \ell - w_A$ with $w_B \in \{0, \dots, \ell - 1\}$ forces $w_B - w_A = 2w_B - \ell \in [-\ell, \ell - 2]$. Since $\ell \mid (w_B - w_A)$, only two values are possible:
- **Subcase 1a ($w_B - w_A = -\ell$, i.e., $w_B = 0, w_A = \ell, a_j - b_j = -1$):** Here $W \subseteq A$, so $N_G(D_j \cap A) \subseteq D_j \cap B$ for every $j$. If $a_j = 0$ for all $j$, then $n = |W \cap A| = \ell$ and $G = K_{\ell,\ell}$, contradicting $G \neq K_{\ell,\ell}$. Thus some $D_j$ has $1 \le a_j \le n - \ell \le n - 2$, and Lemma 6.0 ($m = 2$) gives $|N_G(D_j \cap A)| \ge a_j + 2 > a_j + 1 = b_j \ge |N_G(D_j \cap A)|$, contradiction!
- **Subcase 1b ($w_B - w_A = 0$, i.e., $w_A = w_B = \ell / 2 \ge 2$ and $a_j = b_j$ for all $j$):** Every $w \in W$ touches every $D_j$, $N_G(D_1) = W$, and $D_1$ is balanced. Lemma 6.4 yields a non-conformal cycle isolating $D_1 \setminus V(C)$ with parity imbalance $+1$, contradicting cycle-conformality.

#### Case 2: $\kappa(G) = \ell - 1$ ($\ell \ge 5$).
Let $k := \ell - 1 \ge 4$. By Theorem 6.3(1), any atom $C_1$ of $G$ satisfies $|C_1| \ge \ell + 1$, and $C_1 \cap A \neq \emptyset$ (any $y \in C_1 \cap B$ has neighbors in $C_1 \cup T$ with $|T| = \ell - 1 < \ell$). Fix $v \in C_1 \cap A$ and set $H := G - v$. By Theorem 6.3(3) (**Atom Deletion Connectivity Boost**), $\kappa(H) = k = \ell - 1 \ge 4$.

By Lemma 6.2 and **Watkins–Mesner (1967, Theorem 1)** applied to $N_G(v) \subset V(H)$ ($|N_G(v)| = k + 1$), there exists a cut $S = S_A \sqcup S_B \subset V(H)$ of size $|S| = \ell - 1$ such that $H - S$ has $r \ge \ell$ components $D_1, \dots, D_r$. Because $\kappa(H) = |S|$, every $s \in S$ sends $\ge 1$ edge into each of the $r \ge \ell$ components $D_1, \dots, D_r$ while $\deg_H(s) \le \ell$. Therefore:
- $r = \ell$ exactly;
- $S \cap N_G(v) = \emptyset$ (every $s \in S$ has $\deg_H(s) = \ell$);
- Every $s \in S$ sends **exact $1$ edge** into each $D_j$ ($1 \le j \le \ell$) and $0$ edges inside $S$.

Let $d_j := |E_G(v, D_j \cap B)| \ge 0$ ($\sum_{j=1}^\ell d_j = \ell$). Counting edges in each $D_j$ gives $\ell a_j = e(D_j) + s_B$ and $\ell b_j = e(D_j) + s_A + d_j$, so

$$\ell(b_j - a_j) = s_A - s_B + d_j \in [-(\ell - 1),\ 2\ell - 1] \qquad (1 \le j \le \ell).$$

Hence $b_j - a_j \in \{0, 1\}$ for every $j = 1, \dots, \ell$.
- If **$b_j - a_j = 1$ for all $j$**: summing $s_A - s_B + d_j = \ell$ over $j = 1, \dots, \ell$ yields $\ell(s_A - s_B) + \ell = \ell^2$, forcing $s_B = 0, s_A = \ell - 1$, and $d_j = 1$ for all $j$. Since $S \subseteq A$ and $v \in A$, $N_G(D_j \cap A) \subseteq D_j \cap B$; just as in Subcase 1a, either $a_j = 0$ for all $j$ ($G = K_{\ell,\ell}$) or brace Lemma 6.0 ($m=2$) gives a contradiction at some $a_j \ge 1$.
- Otherwise at least one component has $b_j - a_j = 0$, forcing $d_j = s_B - s_A \ge 0$, hence $s_B \ge s_A$. Let $p_+$ be the number of components with $b_j - a_j = 1$; each such component has $d_j = \ell + (s_B - s_A) \ge \ell$. Since $\sum d_j = \ell$, only $p_+ \in \{0, 1\}$ is possible:
  - **$p_+ = 0$ ($\ell \ge 6$ even):** Every component satisfies $a_j = b_j$ and $d_j = s_B - s_A$, so $\ell(s_B - s_A) = \ell \implies s_B - s_A = 1$, $d_j = 1$ for all $j$, and $s_A = \frac{\ell}{2} - 1 \ge 2, s_B = \frac{\ell}{2} \ge 3$. Setting $W := S \cup \{v\}$ gives $|W| = \ell$, $w_A = \frac{\ell}{2} \ge 3, w_B = \frac{\ell}{2} \ge 3$, every vertex of $W$ adjacent to every $D_j$, and Lemma 6.4 yields a non-conformal cycle isolating $D_1 \setminus V(C)$.
  - **$p_+ = 1$ ($\ell \ge 5$ odd):** Relabel so $b_1 - a_1 = 1$, forcing $d_1 = \ell$, $d_2 = \dots = d_\ell = 0$, and $s_A = s_B = \frac{\ell - 1}{2} \ge 2$. Here $v$ has **zero edges** to $D_2, \dots, D_\ell$, so $N_G(D_j) \subseteq S$ for every $2 \le j \le \ell$, $|D_j \cap A| = |D_j \cap B|$, and every $s \in S$ touches every $D_j$. Applying Lemma 6.4 to $(W := S; D_2, \dots, D_\ell)$ constructs a cycle $C \supseteq S$ in $G - v - D_1$ isolating $D_2 \setminus V(C)$ with parity imbalance $+1$, contradicting cycle-conformality.

**Deduction of Corollaries 6.5a & 6.5b:** For $\ell = 4$, Theorem 6.1 forces $\kappa(G) = 4 = \ell$, falling in Case 1. For $\ell = 5$, Theorem 6.1 forces $\kappa(G) \in \{4, 5\} = \{\ell - 1, \ell\}$, falling in Case 1 or Case 2. $\blacksquare$

---

## 4. Universal Cut Bounds for $\ell \ge 6$ ($4 \le k \le \ell - 1$)

### Theorem 6.6 (`PROVED`, Cut-Crossing Bound, Exact Cut-Balance Principle, $i_G(T) < k$ & $\zeta(G-v) \ge k + 1$)
*Let $G = (A, B)$ be an $\ell$-regular cycle-conformal brace ($G \neq K_{\ell,\ell}$) with $\kappa(G) = k \in \{4, \dots, \ell - 1\}$. Then:*

1. ***(Universal Cut-Crossing Identity)*** *For every $S \subseteq A$ with $T = N_G(S) \subseteq B$ and every cycle $C \subseteq G$,*
   $$2\bigl(|V(C) \cap T| - |V(C) \cap S|\bigr) = |E(C) \cap E(T, A \setminus S)| \le 2(|T| - |S|).$$
   *Moreover, if any cycle $C$ crosses $E(T, A \setminus S)$ at least $2(|T| - |S|) + 2$ times, then $S \setminus V(C) \neq \emptyset$ and $|T \setminus V(C)| < |S \setminus V(C)|$, breaking cycle-conformality via Hall's condition.*

2. ***(Exact Cut-Balance Principle)*** *For any separating set $T = T_A \sqcup T_B$ ($|T| = k$) isolating a union of components $D_1$ of $G - T$ with imbalance $d_1 := |D_1 \cap B| - |D_1 \cap A|$, and any cycle $C \supseteq T$,*
   $$\Delta_1(C) := \frac{e_1(C) - f_1(C)}{2} = |V(C) \cap D_1 \cap B| - |V(C) \cap D_1 \cap A| = d_1,$$
   *where $e_1(C) := |E(C) \cap E(T_A, D_1 \cap B)|$ and $f_1(C) := |E(C) \cap E(T_B, D_1 \cap A)|$.*

3. ***(Component-Index Bound)*** *Every $k$-cut $T$ of $G$ satisfies $i_G(T) \le k - 1$.*

4. ***(Atom Cyclability Bound)*** *Every atom $C_1$ of $G$ and every $v \in C_1$ satisfy $\zeta(G - v) \ge k + 1$.*

#### Proof
**(1)** Summing degrees in $C$ along $S \subseteq V(G)$ and $T = N_G(S)$ gives $2|V(C) \cap S| = |E(C) \cap E(T, S)|$ and $2|V(C) \cap T| = |E(C) \cap E(T, S)| + |E(C) \cap E(T, A \setminus S)|$, yielding the exact identity. In $G - V(C)$, Hall's condition requires $|T \setminus V(C)| \ge |S \setminus V(C)|$, equivalent to $|V(C) \cap T| - |V(C) \cap S| \le |T| - |S|$. If $|E(C) \cap E(T, A \setminus S)| \ge 2(|T| - |S|) + 2$, then $|S \setminus V(C)| \ge |T \setminus V(C)| + 1 \ge 1$ automatically and Hall fails.

**(2)** Restricting $C$ to $D_1$ decomposes $C \cap D_1$ into vertex-disjoint alternating paths in $D_1$ whose endpoints connect to $T_A$ (entering in $B$, $e_1(C)$ times) and $T_B$ (entering in $A$, $f_1(C)$ times). Each path contributes $\frac{1}{2}\bigl((\#\text{ ends in } B) - (\#\text{ ends in } A)\bigr)$ to $|V(C) \cap D_1 \cap B| - |V(C) \cap D_1 \cap A|$, giving $\frac{e_1(C) - f_1(C)}{2}$. Since $T \subseteq V(C)$, $D_1 \setminus V(C)$ is a union of components of $G - V(C)$ and must have $0$ net bipartition imbalance, forcing $\Delta_1(C) = d_1$.

**(3)** Suppose a $k$-cut $T = T_A \sqcup T_B$ has $i_G(T) = r \ge k$ components $D_1, \dots, D_r$. Since $|T| = \kappa(G)$, every vertex of $T$ touches every $D_j$.
- If $t_A \ge 2, t_B \ge 2$, routing $k$ components $D_1, \dots, D_k$ between two cyclic orders of $T$ puts $(T_A, T_A)$ across $D_1$ ($\Delta_1 = +1$) vs $(T_B, T_B)$ across $D_1$ ($\Delta_1 = -1$), contradicting (2).
- If $t_B = 1, t_A = k - 1 \ge 3$ (or $t_A = 1, t_B \ge 3$), two cyclic orders achieve $\Delta_1 = +1$ vs $0$ (or $-1$ vs $0$), contradiction.
- If $t_B = 0$ ($T \subseteq A$; symmetric if $t_A = 0$), every vertex of $D_j \cap B$ would have $\deg_G \le k < \ell$ if $a_j = 0$, so $a_j \ge 1$ for all $j$, hence Lemma 6.0 gives $b_j - a_j \ge 2$, giving $k = t_A - t_B = \sum (b_j - a_j) \ge 2r \ge 2k$, contradiction.

**(4)** Fix $v \in C_1$ (by symmetry $v \in A$), so $H := G - v$ has $\kappa(H) = k \ge 4$ (Theorem 6.3). If $\zeta(H) = k$, **Watkins–Mesner (1967, Theorem 1)** gives a $k$-cut $S$ of $H$ with $i_H(S) = r \ge k + 1$ components $D_1, \dots, D_r$, and every vertex of $S$ touches every $D_j$.
- *If $v$ touches every $D_1, \dots, D_r$:* Then $T^* := S \cup \{v\}$ is a $(k+1)$-cut of $G$ with $r \ge k + 1 = |T^*|$ components and every $w \in T^*$ touching every $D_j$; applying (3)'s exact two-cycle $\Delta_1$-contradiction eliminates $t^*_B \ge 1$, while $t^*_B = 0$ forces $b_j - a_j \ge 2$ on any $a_j \ge 1$ and $b_j - a_j = 1$ (only if $\ell = k + 1$) on $a_j = 0$, giving either $G = K_{\ell,\ell}$ or $\sum (b_j - a_j) \ge \ell + 1 > k + 1$, contradiction.
- *If $v$ misses some component $D_1$:* Then $N_G(D_1) \subseteq S$, so any cycle $C \subseteq H$ visiting $S$ via $D_1, \dots, D_k$ isolates $D_1 \setminus V(C)$ in $G - V(C)$ and forces $\Delta_1(C) = |D_1 \cap B| - |D_1 \cap A|$. Just as in (3), this eliminates $s_A \ge 1$ with $s_B \ge 1$; $s_B = 0$ reduces to $T^* = S \cup \{v\} \subseteq A$ above; and $s_A = 0$ ($S \subseteq B$) gives $b_j \ge \ell - k \ge 1$ ($b_j \le n - k \le n - 2$) and $N_G(D_j \cap B) \subseteq (D_j \cap A) \cup \{v\}$, so Lemma 6.0 ($m=2$) gives $a_j - b_j \ge 2 - 1_{d_j > 0} \ge 1$ for all $j = 1, \dots, r$, forcing $k - 1 = |S| - 1 = \sum_{j=1}^r (a_j - b_j) \ge r \ge k + 1$, contradiction! $\blacksquare$

---

## 5. Closing $4 \le \kappa(G) \le \ell - 1$ & Full Resolution Without Regularity

The low-connectivity cut arguments, independent-set cyclability, and degree-three propagation use only Lean's standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). The final necessity proofs for Conjectures 1.4 and 1.5 also use `watkins_mesner_theorem_1` (WM1) for minimum degree at least four and `watkins_mesner_theorem_2` (WM2) for the cubic case.

1. **Constructive Menger & Fan Routing (`SGraph.menger_AB`, `SGraph.menger_fan`, Göring 2000)**: Finite augmenting-path construction of $t$ disjoint $A_0$--$B_0$ paths or an $(s+1)$-fan from $w$ to $V(C)$ together with rerouting bounds on minimum separators.
2. **Minimum-Degree Closed-Piece & Strong Atom Expansion (`closed_piece_bounds_of_minDeg`, `strong_atom_boundary_expansion`)**: Whenever $C_1 \sqcup C_2 \sqcup T = V(G)$ is a closed split with $k + 1 \le \delta(G)$, $|C_1 \cap A|, |C_1 \cap B| \ge 3$, $|C_1| \ge k + 2$, and $|C_1 \cap A| + 2 \le |C_1 \cap B| + |T \cap B|$ (and symmetrically). For a $k$-atom $C_1$ ($|C_1| \ge k + 1$), every nonempty $Y \subseteq T$ satisfies $|N_{C_1}(Y)| \ge |Y| + 1$.
3. **Sharp General Degree-Constrained Partition Lemma (`SGraph.partition_lemma_general`, `SGraph.partition_lemma_sharp`, `exact_partition_lemma_gen`)**: For any finite simple graph $G$ with partition $V = C_1 \sqcup C_2 \sqcup T$ ($|T| = k$, no $E(C_1, C_2) = \emptyset$ needed) and integer $b \ge 0$, if $d_G(w) \ge k + 2b$ for all $w \in T$, maximizing $\Phi(M_1)$ over $T = M_1 \sqcup M_2$ yields $d_{C_i}(w) + d_{M_i}(w) \ge |M_i| + b$ for every $w \in M_i$ (constructive in $O(k|V|)$ greedy $\Delta\Phi \ge 2$ moves, sharp at $k + 2b - 1$; Lovász 1966 / Borodin–Kostochka 1977 / Schweser–Stiebitz 2021 family via $H = \overline{G[T]}$).
4. **$k$-Cut Path Extension & Two-Side Gluing (`universal_k_cut_path_extension`, `glue_two_side_cycle_balance`)**: Absorbs any $S \subseteq T$ with $d_{C_i}(w) + d_S(w) \ge |S| - 1$ into a simple $x$--$y$ path containing at least three vertices in $G[C_i \cup S]$ (without requiring $G[C_i]$ to be connected); gluing opposite sides forces exact side balance in $C_1 \cup S_1$.
5. **Non-Regular Connectivity Lifting (`theorem_nonregular_high_connectivity` -> `theorem_nonregular_kappa_ge_minDeg`)**: Applying $b = 0$ eliminates all mixed $k$-cuts at $4 \le k \le \delta(G) - 1$ (`theorem_no_mixed_cut_lt_minDeg`), and applying $b = 1$ eliminates all one-sided $k$-cuts at $4 \le k \le \delta(G) - 2$ (`theorem_no_onesided_cut_le_minDeg_sub_two`). Picking a global $(\delta - 1)$-atom $(C_1, T)$ after mixed cuts are excluded (so $T$ is guaranteed one-sided) and splitting on whether any $z \in T$ sends $\ge c_1 + 1$ edges into $C_1$ vs bounded $\le c_1$ eliminates one-sided $(\delta - 1)$-cuts too, yielding $\kappa(G) = \delta(G)$ whenever $G \neq K_{n,n}$.
6. **Degree-Sum Staircase & Regular Low-Connectivity Elimination (`theorem_kappa_lt_deg_impossible`)**: For $\ell$-regular braces with $T \subseteq B$ and $c_1 = |C_1 \cap A| - |C_1 \cap B| \in [2, k - 2]$, $\sum_{t \in T} d_{C_1}(t) = \ell c_1$. Sorting $T$ non-decreasingly by $d_{C_1}$ forces $d_{C_1}(x_i) \ge i + 1$ on the heaviest $(c_1 + 1)$-suffix, triggering `atom_one_sided_cyclability_contradiction` (which inductively uses an $(m + 3)$-fan to preserve $s = m + 2$ protected vertices and bounds $q := |V(C) \cap T| \ge c_1 + 1$).
7. **Strong Conjecture $\delta \ge 4$ via Constructive Independent-Set Cyclability & WM1 (`StrongConjecture.lean`)**: `dirac_independent_set_B_cycle` constructively routes any $m$-element independent set $Q \subseteq U \cap B$ onto a simple cycle in $m$-connected $G[U]$. Taking $v$ of minimum degree $\delta \ge 4$ forces $\kappa(G - v) = \delta - 1 \ge 3$ (else $N(v)$ is cyclable), and Watkins–Mesner Theorem~1 produces $\ge \delta$ components contradicted by Parity-Swap (mixed $W$) or $+2$/$+1$ Plummer summation (one-sided $W$), proving `theorem_strong_gorsky_kuske_minDeg_ge_four`.
8. **Internal $4$-Connectivity, Degree-3 Propagation, and the Cubic Case.** The theorem `theorem_brace_three_cut_trivial_A` proves that every $3$-cut in a brace ($n \ge 4$) is one-sided with a singleton side. The theorem `theorem_deg3_implies_cubic` propagates degree $3$ along edges via $2$-fan rerouting. Combining this with the minimum-degree-at-least-four case gives `theorem_strong_gorsky_kuske_dichotomy` ($K_{n,n}$ or $3$-regular), which uses WM1. The cubic theorem `theorem_cubic_brace_zeta_ge_three` uses WM2 to prove $\zeta(G - v) \ge 3$ for cubic braces with $n \ge 4$, yielding `theorem_cubic_cycle_conformal_brace_eq_K33`. Combining the dichotomy and the cubic theorem gives `theorem_strong_gorsky_kuske_full` and `theorem_gorsky_kuske_all_regular`, which use both WM1 and WM2.
9. **Short-Cycle Sharpness (`Extensions.lean`)**: For every $n \ge 4$, $G_n = K_{n,n} - ab$ is a brace whose simple cycles of length $\le 2n - 4$ are all conformal while a simple $(2n - 2)$-cycle omitting $\{a, b\}$ is nonconformal (`kn_minus_edge_is_brace`, `kn_minus_edge_short_cycle_conformal`, `kn_minus_edge_exists_nonconformal_cycle`).

---

## 6. Reproducing the preprint and the formal audit

The manuscript and Lean sources use finite simple graphs. The Lean graph has two disjoint colour classes of equal size. A cycle has distinct vertices and includes its closing edge. A residual perfect matching is a bijection along edges between the surviving shores. The necessity direction of the brace classification, the converse, and their exact hypotheses are visible together in [Classification.lean](lean/GorskyKuske/Classification.lean).

The axiom inventory covers 87 declarations. Of these, 67 use only standard Lean axioms, 11 use only the first external theorem, six use only the second, and three use both in addition to the standard axioms.

The two external declarations are one-way consequences of the printed Theorems 1 and 2 on page 1319. The first gives a cut of size $\lambda$ with at least $\lambda+1$ components at connectivity $\lambda\ge3$. The second supplies the necessary configurations at connectivity two. In both, Dirac's cyclability lower bound and a missed set of size $\lambda+1$ give the equality assumed by Watkins and Mesner. Type I of Theorem 2 includes equality at three components. The Lean version uses only the separator and forbidden-path data needed in the proof. [Watkins and Mesner, 1967](https://doi.org/10.4153/CJM-1967-121-2)

From [`lean/`](lean/) use the pinned Lean 4.36.0 toolchain and run the following commands. The project has no third-party package dependencies.

```powershell
lake build
lake env leanchecker --fresh GorskyKuske
py -3.14 check_axioms.py
```

[Audit.lean](lean/Audit.lean) groups the checked declarations by expected external axiom. [check_axioms.py](lean/check_axioms.py) runs Lean, checks each group, rejects any unlisted axiom, and compares the complete output to [the recorded transcript](lean/AXIOM_AUDIT_OUTPUT.txt). To see the raw output directly run `lake env lean Audit.lean`. The tight-cut theorem and recognition algorithm, complexity of witness construction, the examples outside braces, the two-configuration criterion for arbitrary roots, and the general empty-rectangle lower bound have paper proofs. A twelve-vertex cubic example also contradicts Theorem 1.8 as stated in arXiv:2602.07331v1. Its 78 cycles are conformal and its 20 perfect matchings cover all its edges. The brace classification uses the separate Theorem 1.3.

From the problem directory, run `py -3.14 verify_gorsky_kuske.py` and `py -3.14 verify_extensions.py`. The latter tests 111 tight cuts in 62 small matching-covered graphs, 22,672 balanced residuals in 12 rectangle graphs, and 64,400 triples at all 790 vertex deletions in 80 braces, of which 24,052 triples have degree-three roots. An additional fourteen-vertex brace realizes the two-component obstruction at degree five. The verifier also checks the general empty-rectangle lower bound on 357 incomplete balanced bipartite graphs. These counts describe the enumerated families. The finite checks are independent of the Lean proofs. [Extension verifier](verify_extensions.py)

To rebuild the PDF, run `pdflatex -halt-on-error gorsky_kuske_braces.tex` twice in [`preprint/`](preprint/). The main TeX file reads the two source files in that directory. [PDF](preprint/gorsky_kuske_braces.pdf) · [Main LaTeX source](preprint/gorsky_kuske_braces.tex)

### Exploratory Finite Witness & Property Suite (`verify_gorsky_kuske.py`)
The script [`verify_gorsky_kuske.py`](verify_gorsky_kuske.py) uses Tool #6 ([`tools/cycle_conformal_brace.py`](../../tools/cycle_conformal_brace.py)) for concrete sanity checks (`[1/15]`–`[15/15]`):
1. **Exhaustive audit of all braces on $n = 3, 4, 5$** (up to $10$ vertices): $K_{3,3}, K_{4,4}, K_{5,5}$ are the unique cycle-conformal braces;
2. **36-vertex $4$-regular Subcase-1b brace**: exact $4$-regularity, $\kappa = 4$, exact $2$-extendability, and explicit non-conformal Parity-Swap Cycle leaving an isolated $5$-vertex odd remnant;
3. **56-vertex $5$-regular Case-2 witness brace**: exact $5$-regularity, exact $2$-extendability, and explicit non-conformal Parity-Swap Cycle isolating an odd $7$-vertex remnant;
4. **20-vertex $5$-regular $\kappa = 4$ Atom-Boost brace**: exact $5$-regularity, Hall $+2$ brace check, $\kappa(G) = 4$, atom $|C_1| = 8 \ge 6$, and $\kappa(G - v) = 4$ for every $v \in C_1$;
5. **36-vertex $5$-regular matching-cut brace**: exact cut-crossing identity $2(|V(C) \cap T| - |V(C) \cap S|) = 6 = |E(C) \cap F|$ and Hall failure $|S \setminus V(C)| = 5 > 4 = |T \setminus V(C)|$;
6. **Adversarial $4$-cut $\Delta_1$-variation suite** across all 7 degree splits confirming $|\{\Delta_1(C)\}| \ge 2$;
7. **Quadratic-Potential Partition Lemma check** across 90 synthetic cut instances ($b \in \{0, 1\}$, $k \in \{4, 5, 6\}$);
8. **Degree-Sum Staircase inequality check** ($f(x_i) \ge i + 1$ for $2 \le i \le c_1$) across 936 sorted degree profiles ($\ell \in \{5, 6, 7, 8\}$);
9. **$k$-Cut Path Extension & Two-Side Gluing witness** confirming glued cycle length $14$ produces a Hall $+1$ remnant deficit in $C_1$;
10. **Non-regular $\kappa(G) \ge \delta(G) - 1$ verification** across 33 braces with $\delta(G) \ge 4$ on $n = 4, 5$;
11. **Cubic braces & non-brace contrast**: $Q_3$, Heawood, Möbius–Kantor ($\zeta(G - v) \ge 3$), Pappus, Desargues ($N(v)$ cyclable), plus a 12-vertex cubic bipartite non-brace with a $3$-cut leaving $|D| = 5, |R| = 4$;
12. **Internal $4$-connectivity & non-regular braces**: exhaustive audit across all $209$ braces on $n = 4$ ($1088$ $3$-cuts) plus explicit non-regular braces with $\delta = 3, 4, 5$;
13. **Constructive independent-set cyclability**: exhaustive verification on $Q_3 - v$ ($m = 2$), non-regular $n = 5$ ($m = 3$, 10 triples), and Heawood $- v$ ($m = 2$, 21 pairs);
14. **Sharp general Partition Lemma ($k + 2b$)**: 160 general simple graphs with cross-edges between $C_1, C_2$ ($b \in \{0,1,2,3\}, k \in \{3,4,5,6\}$, each greedy move increasing $\Phi$ by at least $2$) and 20 exact sharpness counterexamples at $k + 2b - 1$;
15. **Short-cycle sharpness ($K_{n,n} - ab$, $n = 4, 5, 6$) & even cycles ($C_{2n}$, $n = 3..6$)**: verifies $K_{n,n} - ab$ is a brace with all cycles of length $\le 2n - 4$ conformal and a nonconformal $(2n - 2)$-cycle, while $C_{2n}$ is cycle-conformal yet not a brace.

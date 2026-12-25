# Deterministic path orders for simultaneous hit capacities

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 5](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/f21b168edc67e61e394ec6c05659f0fcc61c183b/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Independent statements](Challenge.lean) · [Proofs](TetraStereo/HitOrder.lean) · [Comparison](verification/report.json) · [Replay](verification/checker.log)

**Which integer capacities at the vertices permit a strict win?** On every finite graph with unit edge weights, the minimal feasible vectors are precisely the increasing path counts of acyclic orientations induced by vertex orders. Distinct orientations give incomparable vectors. Thus the capacity problem, which permits an arbitrary finite alphabet and real gains, reduces exactly to a finite search over orientations. Even a graph with just one edge of larger weight can violate this characterization.

This is a formal supplement to *Weighted paths, joint margins and integer delay*. The point of recording capacities separately is that a minimum total does not tell a designer whether a fixed budget at **each** row suffices. In graph optimization this gives the whole Pareto frontier for unit weights. In particular, it identifies the orientation from a minimal budget, including orientations that need not minimize total cost.

## The capacity problem

Let the finite vertex set be $I$. The weights $q_{ij}$ are symmetric nonnegative integers with zero diagonal. Positive weights specify edges. A legal gain table $g$ has finitely many columns, called probes, and real entries at most one. Each column is positive in at most one row. For distinct $i,j$, every multiset of at most $q_{ij}+1$ probes gives at least one of those two rows a nonpositive total. These tests permit arbitrary repetitions.

A word $w$ counts copies of each probe. A strict win means $\sum_k g_{ik} w_k>0$ for every $i$. Let $H_i=\sum_{k:g_{ik}>0} w_k$ count its hits. A capacity vector $N\in\mathbb N^I$ is feasible if some legal table and winning word have $H_i\le N_i$ at every vertex. The alphabet, table and word may all vary. A feasible $N$ is minimal when every feasible $M\le N$ equals $N$, with inequalities coordinatewise.

A vertex order $f$ gives distinct natural ranks. Direct every edge from lower to higher rank. Its weighted path counts satisfy

$$
p_i(f)=1+\sum_{j:\,f(j)<f(i)}q_{ij}p_j(f).
$$

Each singleton counts once. Distinct increasing paths count separately and each path contributes the product of its edge weights. Write $a_i(f)$ for the same recurrence with each positive weight replaced by one.

## Exact feasibility and reconstruction

For $q_{ij}\in\{0,1\}$ the answer is

$$
N\text{ is feasible}\quad\Longleftrightarrow\quad
\exists f\ \forall i,\ p_i(f)\le N_i .
$$

The [necessity proof](TetraStereo/HitOrder.lean#L156) extracts one order from the activation charges as explained below. The converse uses one probe for each vertex. Its diagonal gain is one. Row $i$ loses $q_{ij}$ on probe $j$ when $j$ precedes $i$, and has zero gain on every other off-diagonal probe. The word with multiplicities $p_i(f)$ has total gain one at every row. The existence statement includes empty graphs and isolated vertices.

Even for arbitrary weights, if $p(f)\le p(t)$ then $p(f)=p(t)$ and the orders agree on every positive edge. To see why, process vertices in order $t$. By induction, the earlier neighbors of $i$ in $t$ remain earlier in $f$ and their counts agree. This already pays the full count $p_i(t)$. An extra predecessor in $f$ would strictly increase the count. Thus $i$ has exactly the same incoming and outgoing neighbors in both orders. Conversely, agreement on all edges makes the recurrences identical. The minimal feasible vectors for unit weights therefore correspond one-to-one with the edge orientations induced by orders. Orderings of nonadjacent vertices need not be recoverable.

## What survives for larger weights

For any strict win, **one** order $f$ and nonnegative integer charges $e_{ij}$ exist with

$$
a_i(f)+\sum_j e_{ij}\le H_i,\qquad
e_{ij}+e_{ji}=(q_{ij}-1)a_i(f)\quad\text{on each edge }i\to j .
$$

Charges vanish on nonedges. This is a necessary condition on weighted capacities. The same order works simultaneously for every nonnegative integer price vector $c$ by pricing each extra unit at the cheaper endpoint,

$$
\sum_i c_i a_i(f) +
\sum_{i\to j} \min(c_i,c_j)(q_{ij}-1)a_i(f)
\le \sum_i c_i H_i .
$$

The [activation lemma](TetraStereo/NoCharge.lean#L20) supplies integer charges $d$ supported on edges, with $X_i=1+\sum_jd_{ij}\le H_i$, and ranks separating the ends of every edge. On a forward edge $i\to j$ it gives

$$
X_i\le d_{ij}+d_{ji},\qquad q_{ij}(X_i-d_{ij})\le d_{ij}+d_{ji}.
$$

Break ties without changing strict comparisons. Induct in order. For every predecessor $k\to i$ the earlier steps give $d_{ik}\ge a_k(f)$. Since $j$ is later, $X_i-d_{ij}$ still covers the singleton and all these predecessor counts, hence is at least $a_i(f)$. The first inequality gives $d_{ji}\ge a_i(f)$ and the second gives $d_{ij}+d_{ji}\ge q_{ij}a_i(f)$. Reserve $a_i(f)$ at $j$ for that edge. After all reservations the remaining pair charges cover $(q_{ij}-1)a_i(f)$. Trim the excess separately on each edge. The allocation stays integral and fits every row. The theorem needs neither a distribution on orders nor a simultaneous split with the division constraints of [the split project](../05-split/README.md).

## An optimal weighted obstruction

For every integer $t\ge2$, take an edge of weight $2t-1$, gain table and word

$$
g=\begin{pmatrix}1&-(t-1)/t\\-1&1\end{pmatrix},
\qquad w=(t,t+1).
$$

A joint win with counts $m,n$ needs $m<n$ and $(t-1)n<tm$. They force $m\ge t$ and $n\ge t+1$, so the pair exclusions through length $2t$ hold. The displayed word wins and uses exactly these capacities. The residual charge bound proves that **every** feasible capacity vector on this graph has total at least $2t+1$. Yet every weighted order needs $2t$ at its later vertex, more than either capacity. Even minimizing the total leaves this obstruction. At $t=2$ the capacities $(2,3)$ fit neither $(1,4)$ nor $(4,1)$.

This explains the difference from the simultaneous expectation in Theorem 18 of the research edition. The theorem there controls expected loaded counts, with possibly nonzero thresholds and tests on available subsets. Here the thresholds are zero, legality tests all short multisets, and the order is deterministic. For larger weights it controls the simple support with the additional shared charges. We make no sufficiency claim for that weighted condition.

## Compared statements and provenance

All nine statements are in the namespace `Replication.GraphMargin`. The first seven in [HitOrder](TetraStereo/HitOrder.lean) extend the research edition.

- [activation_order](TetraStereo/HitOrder.lean#L56) gives the order and exact residual allocation.
- [support_all_prices](TetraStereo/HitOrder.lean#L354) gives the price inequality for a single order.
- [unit_hit_iff](TetraStereo/HitOrder.lean#L156) characterizes feasibility for unit weights.
- [paths_antichain](TetraStereo/HitOrder.lean#L185) proves rigidity under coordinatewise comparison.
- [paths_orientation_iff](TetraStereo/HitOrder.lean#L397) identifies the edge orientation exactly from equality of path vectors.
- [unit_minimal_hits](TetraStereo/HitOrder.lean#L228) characterizes the minimal feasible capacities.
- [weighted_hit_gap](TetraStereo/HitOrder.lean#L245) proves feasibility, total optimality and failure of deterministic weighted domination for the whole two-vertex family.
- [activation_supported](TetraStereo/NoCharge.lean#L20) formalizes Lemma 6, using the original multiplicities for the hit budgets.
- [singleton_delay](TetraStereo/NoCharge.lean#L81) is the one-vertex boundary of Theorem 11. For any nominal natural weight the cheapest path total, geometric sum and strict delay all equal one. The ordered table attains score one.

Equation (1), Section 2.1, Lemma 6 and Theorem 11 of the linked research edition provide the path recurrence, attaining construction and supporting results. The paper discusses prior work on path counts and reachability. The proofs of [Graph](TetraStereo/Replication/Graph.lean) and [Bounds](TetraStereo/Replication/Bounds.lean) adapt the [Graviterra Lean archive](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication), including GraphOrder, SplitFlow and the DelayTriangle modules. The earlier [two-statement project](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges) supplies NoCharge. Novelty relative to the wider literature is unknown.

Michael J Reale directed the research. AI assistance covered mathematics, Lean proofs, checks and writing. No independent human review of this supplement is claimed. The project uses Apache-2.0. The allowed Lean axioms are propositional extensionality, classical choice and quotient soundness. The independent challenge contains statement placeholders. Solution imports the completed proofs without importing Challenge.

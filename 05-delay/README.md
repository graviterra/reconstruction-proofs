# Weighted paths, optimal joint margins and integer delays

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md)

**The best common margin on a nonempty finite graph is $1/P$, where $P$ is the least total weighted path count over all vertex orders.** The eight [comparison statements](Challenge.lean) give the attaining table, a matching upper bound, exact delays for two graph families and tests for the general integer bound.

## Pair exclusions and the optimum

Weights $q_{ik}$ are symmetric nonnegative integers with zero diagonal. A legal real gain table has finitely many probes, gains at most one and at most one positive row per probe. For distinct $i,k$, no multiset of at most $q_{ik}+1$ probes gives both rows positive total gain. A word records nonnegative integer multiplicities. A strict win gives every row positive total gain.

An order $f$ assigns distinct natural ranks. Its weighted path counts include singleton paths. Write $a_i(f)$ for the count ending at $i$ and $P$ for the minimum total.

$$
a_i(f)=1+\sum_{j:f(j)<f(i)}q_{ij}a_j(f),\qquad P=\min_f\sum_i a_i(f).
$$

[`Graviterra.Delay.graph_margin`](TetraStereo/Proof.lean#L11) gives a minimizing order with count vector $a$. Its table pays one on the diagonal and charges row $i$ a loss $q_{ij}$ on each earlier probe $j$, with all other entries zero. The word $a$ scores one on every row. Every strict win on this table uses at least $a_i$ copies of each probe $i$. The distribution $a/P$ therefore attains margin $1/P$ on all rows.

For each competing legal table, the theorem supplies a single distribution on rows under which every probe has expected gain at most $1/P$. This bounds the minimum row score of every probability distribution on probes. The integer conclusions have different hypotheses.

- When the positive entries within each row are constant, every strict win has length at least $P$. The constant may vary from row to row.
- For any legal table, scoring at least a common nonnegative integer $t$ on every row requires at least $tP$ probes.

## Sharp delays with arbitrary positive gains up to one

In each case a legal table attains score one on every row at the stated length, and every strict win on every legal table has at least that length.

- [`Replication.GraphMargin.odd_cycle_delay`](TetraStereo/Replication/Bounds.lean#L611) applies when the positive edges form an odd cycle of length $n\ge3$. The delay is $n$ plus the sum of edge weights plus the smallest product of two incident edge weights.
- [`Replication.GraphMargin.heavy_edge_delay`](TetraStereo/Replication/Bounds.lean#L1010) treats an $n$-vertex clique with $n\ge2$. All edges have weight $q>0$ except a designated edge of weight $q+z$, where $z\ge0$. The delay is $\sum_{k=0}^{n-1}(q+1)^k+z$.
- [`Graviterra.Delay.pentagon`](TetraStereo/Proof.lean#L101) gives delay **28** for cyclic weights $2,5,3,4,3$, attained on five probe types.

## Equivalent bounds and a trade criterion

The universal order bound asks whether every strict win on any legal table admits an order whose total path count is at most the word length.

- [`Replication.GraphMargin.order_iff_priced`](TetraStereo/Replication/Bounds.lean#L576) proves equivalence to the priced assertion. For nonnegative integer thresholds $r_i$ and prices $c_i$, a word beating all thresholds must admit an order for which $\sum_i c_i x_i\le\sum_i c_i N_i$. Here $x_i$ replaces the initial one in the recurrence by $1+r_i$, and $N_i$ counts the word's positive hits on row $i$.
- [`Replication.GraphMargin.order_iff_bounded`](TetraStereo/Replication/Bounds.lean#L579) proves equivalence to an additive bound on the excess of minimum order cost over word length for each fixed finite pair of vertex and probe sets.
- [`Replication.GraphMargin.gap_dichotomy`](TetraStereo/Replication/Bounds.lean#L582) gives the alternative if the universal bound fails. The excess is then arbitrarily large even with the vertex and probe sets fixed. The weights, table and word may vary.
- [`Replication.GraphMargin.DelayCover.unrestricted_iff`](TetraStereo/Replication/Bounds.lean#L1516) assumes a cheapest order of cost $m+1$ with $m>0$. On $m$ probe types, mark each nonempty short word at one or both endpoints of every pair whose exclusion applies to it. The strict-win lower bound $m+1$ for this graph holds exactly when every such cover has a row where a nonnegative integer combination of at most $m$ distinct marked words gives the same positive multiplicity to every probe.

## Scope

The equivalences and dichotomy do not decide the unrestricted order inequality on arbitrary graphs. The [forest project](../05-forest/README.md) handles stars, cuts, the failure of integral splits and the forest existence proof. See the [subset theorem](../05-subsets/README.md) for simultaneous bounds on arbitrary graphs and the [separate equality paper](https://hexagonmath.org/2612.06621v1) for unrestricted integer delay.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

# Graviterra · Simultaneous prefix bounds on every finite graph

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-simultaneous) · [Registration scope](../README.md#palomar-preflight-and-intake)

## The conclusion

Fix a finite weighted graph and a legal real gain table. Expand a strictly winning word into its individual positions. A row may have arbitrary unequal positive gains at most one. At most one row gains at any one position. For each pair of distinct rows \(i,k\), no multiset of at most \(q_{ik}+1\) probes gives both rows positive total. Each row's total exceeds its nonnegative integer threshold \(r_i\).

Let \(P_i\) be the positions giving row \(i\) a positive gain. Its neighbor bill is

\[
 B_i=r_i-\sum_{k:q_{ik}>0}\sum_{j\in P_k}g_{ij}.
\]

Let \(t_i\) be the minimum number of elements of \(P_i\) whose gains sum to more than \(B_i\). Taking the largest gains first gives the same minimum.

**One finite distribution on total orders works for all vertices simultaneously.** An order \(f\) defines counts recursively by

\[
 x_i(f)=1+r_i+\sum_{k:f(k)<f(i)} q_{ik}x_k(f).
\]
The distribution satisfies \(\mathbb E[x_i]\le t_i\) for every \(i\). In particular for every nonnegative integer price vector \(c\), some order satisfies
\(\sum_i c_i x_i\le\sum_i c_i t_i\).

This applies to cycles and to disconnected graphs. The distribution can depend on the table and word. It need not have the particular edge marginals in the forest construction. The common-threshold sampler in the article has no new guarantee from this proof. Theorem 17's separate forest argument is useful because its version for expanded positions needs only the subset test. This proof uses the original legality test allowing repetitions. The [stronger subset theorem](../05-subsets/README.md) removes that extra assumption on every graph.

## Why the implication works

1. [DelayEquality](TetraStereo/DelayEquality.lean) proves the unrestricted order lower bound by induction with residual demands. The proof comes from the separate Graviterra paper *The exact integer delay under pairwise exclusions*. The original proof is used here as a dependency.
2. [Prefix](TetraStereo/Prefix.lean) proves the equivalence of the universal order lower bound and a simultaneous prefix law. Integer prices separate an infeasible vector from the feasible expected costs. Trimming hits relates exact prefix sizes to the price tests.
3. [Prune](TetraStereo/Prune.lean) replaces losses on nonneighbors' hits and unassigned positions by zero. This preserves legality, all positive gains and every loss incurred on a neighbor's hit. The winning inequalities survive. The full prefix bill for the pruned table now equals the neighbor bill for the original table.
4. [Simultaneous](TetraStereo/Simultaneous.lean) combines these results, transports the exact prefix minima, handles multiplicities by indexing copies separately, and derives the priced consequence.

The independent [statements](Challenge.lean) specify the five targets. [Comparator](verification/report.json) and [local module replay](verification/checker.log) cover the combined proof. The argument needs no assumption about which individual sampler achieves the law.

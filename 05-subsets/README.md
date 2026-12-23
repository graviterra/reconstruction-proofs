# Graviterra · A simultaneous order theorem from subset tests

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-subsets) · [Registration scope](../README.md#palomar-preflight-and-intake)

The [expanded-position theorem](TetraStereo/General.lean) removes the forest hypothesis of Theorem 17. It retains the assumption that pair exclusions hold on **subsets of the given positions**. No test can reuse a position. The graph is arbitrary, finite, symmetric and naturally weighted with zero diagonal.

Write \(P_i\) for the positions with strictly positive gain at row \(i\). Assume gains at most one, at most one positive row per position, and total gain above the nonnegative integer threshold \(r_i\) for each row. For distinct \(i,k\), each subset of size at most \(q_{ik}+1\) gives at least one of those two rows a nonpositive total.

Define \(M_i\) to be the smallest cardinality of a subset of \(P_i\) on which the gain exceeds

\[
r_i-\sum_{k:q_{ik}>0}\sum_{j\in P_k}g_{ij}.
\]

There exists one finite probability law on orders \(f\) for which
\[
x_i=1+r_i+\sum_{k:f(k)<f(i)}q_{ki}x_k,
\qquad \mathbb E[x_i]\le M_i\le |P_i|
\]
simultaneously at every row. For every nonnegative integer price vector \(c\), some order of positive probability satisfies \(\sum_i c_i x_i\le\sum_i c_i M_i\). The law is chosen before \(c\). The order attaining the price guarantee may depend on \(c\).

The alphabet with repeated probes has the same conclusion when pair tests are restricted to subwords of the given word. In this version \(1+r_i\le M_i\le\mathrm{hits}_i\). The [earlier proof using unrestricted pair tests](../05-simultaneous/README.md) is useful for seeing how the universal delay theorem connects to the simultaneous law.

## The new proof

The capacity bound on each column is preserved through the argument. Expanding a word into positions turns every subword into a subset. [Limited](TetraStereo/Limited.lean) proves this reduction, and [OnceRoom](TetraStereo/OnceRoom.lean) checks the induction on residual demands with each position available only once. The order lower bound follows without any extra pair tests.

[OncePrice](TetraStereo/OncePrice.lean) proves that the two successive vertex extensions used to encode prices and demands preserve these bounds. [OncePrefix](TetraStereo/OncePrefix.lean) applies the resulting price tests to the indicator word left by trimming. The separation argument then provides a single distribution. [OncePrune](TetraStereo/OncePrune.lean) deletes irrelevant losses to retain only neighbors in each bill. [OrderSample](TetraStereo/OrderSample.lean) realizes the law in the finite sample space used in the paper and proves the positive-mass price guarantee.

## Checked statements

- `limited_order_lower` and `limited_priced_lower` give the order and priced bounds for finite capacities.
- `general_win` is the theorem above in the original expanded-position formulation.
- `limited_expected` is its formulation for a word with bounded multiplicities.

[Independent statements](Challenge.lean) · [Comparator](verification/report.json) · [Kernel replay](verification/checker.log)

The result is existential. It gives no guarantee for a particular prescribed sampling procedure or for fixed edge marginals.

# Graviterra · Rounding a simultaneous integer split to a priced path order

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-split) · [Registration scope](../README.md#palomar-preflight-and-intake)

Paper 5, *Weighted paths, joint margins and integer delay*, asks in Section 8 whether every winning word admits a simultaneous integer split. Proposition 14 in the companion forest project gives a counterexample. This project proves why such a split suffices whenever one exists.

Let \(d_{ij}\) be nonnegative integers with zero diagonal and put \(X_i=1+\sum_j d_{ij}\le N_i\). Suppose every distinct pair satisfies
\[
q_{ij}\le
\left\lfloor \frac{d_{ij}}{X_j-d_{ji}}\right\rfloor+
\left\lfloor \frac{d_{ji}}{X_i-d_{ij}}\right\rfloor.
\]
Then for every nonnegative integer price vector \(c\) there is a total order \(f\) whose path counts obey \(\sum_i c_i a_i(f)\le\sum_i c_i N_i\). The order may depend on the prices.

## Proof and comparisons

The [proof](TetraStereo/SplitOrder.lean) ports the earlier Graviterra argument. Each rounding step replaces two opposite positive multiplicities with one directed multiplicity. Recomputing the charges gives two possible bills whose weighted average is bounded by the original bill. Choosing the cheaper option reduces the number of directed arcs. The final vertex budgets order the remaining arcs and dominate the increasing path counts.

The namespace is `Replication.GraphMargin`.

* `split_order_weighted` bounds the priced path total by the priced row totals.
* `split_order` specializes to unit prices.
* `split_budget` uses the printed denominators and the supplied row budgets.

[Independent statements](Challenge.lean) · [Metadata](formalization.yaml) · [Comparison](verification/report.json) · [Kernel replay](verification/checker.log)

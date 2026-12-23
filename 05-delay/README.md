# Weighted paths, optimal joint margins and integer delays

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-delay) · [Registration scope](../README.md#palomar-preflight-and-intake)

Weighted increasing paths in a vertex order give the optimal simultaneous margin under pairwise exclusions. This project also treats delay formulas for two graph classes, the integer target, equivalent global bounds and the exact trade test.

## Compared targets

- Graviterra.Delay.graph_margin — The reciprocal weighted path optimum is the sharp normalized margin. Includes the integer target bound.
- Replication.GraphMargin.odd_cycle_delay — The strict delay formula for odd cycles under the stated cycle hypotheses.
- Replication.GraphMargin.heavy_edge_delay — The clique family with one heavier edge.
- Replication.GraphMargin.order_iff_priced — Equivalence between universal and priced order bounds.
- Replication.GraphMargin.order_iff_bounded — Equivalence with bounded additive gaps.
- Replication.GraphMargin.gap_dichotomy — The dichotomy between the order bound and arbitrarily large losses.
- Replication.GraphMargin.DelayCover.unrestricted_iff — The finite trade criterion for attaining the unrestricted delay.
- Graviterra.Delay.pentagon — The five-cycle example.

## Scope

The equivalences and dichotomy do not decide the unrestricted order inequality on arbitrary graphs. The [forest project](../05-forest/README.md) handles stars, cuts, the failure of integral splits and the forest existence proof. See the [subset theorem](../05-subsets/README.md) for simultaneous bounds on arbitrary graphs and the [separate equality paper](https://hexagonmath.org/2612.06621v1) for unrestricted integer delay.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

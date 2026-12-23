# Weighted paths, optimal joint margins and integer delays

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Local Palomar candidate for [Weighted paths, joint margins and integer delay](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/delay/article.pdf). Publication is on hold.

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

The equivalences and dichotomy do not decide the unrestricted order inequality on arbitrary graphs. A companion project handles stars, cuts and the failure of integral splits. This comparison does not certify the forest existence proof.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

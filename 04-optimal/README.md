# Sharp minimum measurement counts in every dimension

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-optimal) · [Registration scope](../README.md#palomar-preflight-and-intake)

The proof counts polynomials on an affine space of coefficient choices. Each vertex represents a common objective using at most d active rows. Products on positive and negative supports give triangular evaluations in opposite orders. The reversed inequalities supply one more independent evaluation. The resulting sharp vertex bound closes both panel minima using the integer moment construction.

## Compared targets

- Graviterra.Ties.triangle_rank — Bound the size of a triangular family of polynomial evaluations.
- Graviterra.Ties.triangle_extra — Count one additional evaluation when all the original polynomials vanish there.
- Graviterra.Ties.triangular — Separate the signed supports of sparse expressions for a common objective.
- Graviterra.Ties.binomial_split — Combine the two binomial estimates.
- Graviterra.Ties.split_count — Split the cost between positive and negative supports.
- Graviterra.Ties.fiber_count — Apply the two estimates on the affine space of coefficient choices.
- Graviterra.Ties.vertex_full — A panel admitting a vertex spans the ambient space.
- Graviterra.Ties.anti_vertex — Find a vertex for the reversed nonzero inequalities.
- Graviterra.Ties.positive_weights — Separate the given vertices by a positive objective.
- Graviterra.Ties.anti_positive — Separate that objective from an auxiliary reversed vertex.
- Graviterra.Ties.sparse_rank_coefficients — Obtain a sparse expression on a spanning family of tight rows.
- Graviterra.Ties.sparse_coefficients — Apply the expression at every vertex.
- Graviterra.Ties.word_bound — At least two vertices cut out by nonnegative integral rows give a count at most the binomial bound minus one.
- Graviterra.Ties.exact_minima — The least forcing count is k + p_d(k). The least determining count is min(kd, k + p_d(k)).

## Scope

This direct polynomial argument replaces the appeal to the upper bound theorem in the manuscript. Forcing allows any finite competitor. Determination limits competitors to at most k profiles. Spare capacity is a different problem treated separately. No priority claim is made for the argument.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

# Supported activation charges and singleton cliques

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-charges) · [Registration scope](../README.md#palomar-preflight-and-intake)

These two statements cover the normalization on all nonedges in the activation lemma and the singleton case of the clique formula.

## Compared targets

- Replication.GraphMargin.activation_supported — An unrestricted winning word yields row budgets and an acyclic orientation. Charges vanish on all nonedges and both directed inequalities hold.
- Replication.GraphMargin.singleton_delay — On a one-vertex graph the common delay and the path count equal one. The conclusion includes the geometric sum for any natural weight.

## Scope

The charges are indexed by ordered vertex pairs. Only the rank comparisons on positive edges are required. This does not prove the unrestricted delay conjecture.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

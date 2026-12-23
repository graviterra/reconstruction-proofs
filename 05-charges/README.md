# Supported activation charges and singleton cliques

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Local Palomar candidate for [Weighted paths, joint margins and integer delay](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/delay/article.pdf). Publication is on hold.

These two statements cover the normalization on all nonedges in the activation lemma and the singleton case of the clique formula.

## Compared targets

- Replication.GraphMargin.activation_supported — An unrestricted winning word yields row budgets and an acyclic orientation. Charges vanish on all nonedges and both directed inequalities hold.
- Replication.GraphMargin.singleton_delay — On a one-vertex graph the common delay and the path count equal one. The conclusion includes the geometric sum for any natural weight.

## Scope

The charges are indexed by ordered vertex pairs. Only the rank comparisons on positive edges are required. This does not prove the unrestricted delay conjecture.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

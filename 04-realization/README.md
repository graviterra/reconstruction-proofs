# Constructing efficient measurement panels in every dimension

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-realization) · [Registration scope](../README.md#palomar-preflight-and-intake)

An explicit moment construction realizes the Section 7 panel sizes. Choose distinct sets of roots on integer nodes with constant gap parity. Each signed polynomial f is nonnegative there. Its normalization is twice the sum of its values at the first d nodes minus its leading coefficient. This is positive once the initial root set is excluded. The proof constructs integral rows in common coordinates. Each normalized polynomial determines one extreme point, and tightening to observed maxima preserves the selected vertices.

## Compared targets

- Graviterra.Cyclic.even_count — Count a family of roots with every gap of even upper parity.
- Graviterra.Cyclic.alternating_count — Count both gap parities, obtaining at least F(d,p) choices.
- Graviterra.Cyclic.patterns — After excluding the initial d nodes there are still enough distinct root patterns.
- Graviterra.Sign.signs — A single choice of sign makes all the integer evaluations nonnegative.
- Graviterra.Sign.margin — At each missing node a nonzero evaluation has magnitude at least one.
- Graviterra.Sign.polynomial — The signed product is a polynomial with exactly the desired roots, degree, leading coefficient and gap estimates.
- Graviterra.Ties.moment_realization — Normalized polynomials yield distinct extreme points of a single system of nonnegative integer inequalities.
- Graviterra.Ties.signed_selection — Choose the root sets and their signs simultaneously.
- Graviterra.Ties.vertex_realization — Realize k vertices using at most the inverse binomial threshold in dimension d.
- Graviterra.Ties.panels_exist — A common irredundant family has forcing and recovery panels with the two proposed size bounds.
- Graviterra.Ties.cyclic_minima — The matching lower-envelope theorem follows under the stated opposing bound on vertices.

## Scope

Both sizes are upper bounds for the least achievable counts. The two panels may differ, although the basis is common. The final theorem in this package assumes the geometric upper bound for the vertex count explicitly. The construction uses no polyhedral extremal theorem. It makes no priority claim.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

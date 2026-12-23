# A direct lattice proof for three probes

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-three) · [Registration scope](../README.md#palomar-preflight-and-intake)

The proof uses only the origin and the six exposed contacts in the crucial arithmetic step. Integral fractional-part sums for small affine relations force coprimality and a fixed squared deviation. A finite covariance identity gives restrictions on the coefficients. Relative to a triple of maximum absolute determinant, every arrangement of the other three contacts then gives a contradiction.

## Compared targets

- Graviterra.Circuit.covariance — A finite midpoint covariance identity for nonzero, pairwise coprime signed coefficients summing to zero.
- Graviterra.Frontier.contact_empty — No nontrivial convex combination of listed contacts and zero is integral.
- Graviterra.Frontier.sector_circuit — Calculate the restrictions on integer relations involving four contacts and possibly the origin.
- Graviterra.Frontier.six_placed — A maximal determinant triple places the other three contacts in three specified sectors.
- Graviterra.Frontier.sectors — Exclude every sector placement using the restrictions on integer relations.
- Graviterra.Frontier.contact_law — Derive the sector law from the contact configuration.
- Graviterra.Frontier.no_six — Rule out six contacts in dimension three.
- Graviterra.Frontier.direct_bound — Every budget has H(3,N) ≤ 5 without a lattice-width assumption.
- Graviterra.Frontier.three_exact — At every positive budget, J(3,N) = H(3,N) = min(N+2,5).
- Graviterra.Frontier.three_constant — The greatest three-probe value is exactly five.

## Scope

This is an alternative proof of the three-probe result. It bypasses the lattice-width theorem used in the manuscript. It does not prove that theorem in its generality. The older conditional route in 04-width remains independently available. No historical priority claim is made.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

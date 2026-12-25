# A direct lattice proof for three probes

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

For every positive budget N, J(3,N) = H(3,N) = min(N+2,5). The maximum over positive budgets is five and the upper bound H(3,N) ≤ 5 also holds at zero. The proof requires no lattice-width assumption.

A word gives nonnegative integer counts on three probes. Its cost is their sum and each real score row acts by dot product. H is the largest number of rivals that together block every strict root win at costs 1 through N while deletion of any rival restores such a win. For J, each rival must strictly beat the root on a word in that range where the root strictly beats every other rival. The root must also beat all rivals strictly at cost N+1.

In the parity configuration, no nontrivial convex combination of distinct contacts and zero is a lattice point. For n nonzero pairwise coprime signed integers cᵢ summing to zero, suppose four times the squared deviation of the sum of fractional parts of cᵢx from n/2 is constant C whenever no cᵢx is integral. The covariance identity gives 3C = n + (∑ 1/cᵢ)² − ∑ 1/cᵢ². Restrictions on four-contact relations and separating linear forms force six contacts in three dimensions into a set of sectors, then rule out every such placement.

The Lean definition of J requires a private strict win on the deletion witness itself. Section 10 allows a separate outright win. The small gain shift in Section 12 preserves attainable sizes while making each deletion witness strict.

## From lattice points to the bound

A configuration consists of zero, contacts with costs from 1 through N, and a higher point of cost above N, all in the nonnegative integer lattice. They represent every parity pattern. Their convex hull contains no additional lattice points. Each contact has a linear form vanishing on it and strictly positive on every other contact and the higher point.

For the arithmetic step one keeps just zero and the contacts. The sector law combines separation with restrictions on positive integer relations between two pairs of distinct contacts. Choosing a triple of maximum absolute determinant forces each remaining contact into one of three possible sectors. The proof excludes every assignment, including those where several contacts occupy the same sector.

## Compared targets

- Graviterra.Circuit.covariance — For nonzero, pairwise coprime integer coefficients cᵢ with sum zero, assume four times the squared deviation of the sum of fractional parts of cᵢx from half the count n is constant C whenever no cᵢx is integral. Then 3C = n + (∑ 1/cᵢ)² − ∑ 1/cᵢ².
- Graviterra.Frontier.contact_empty — No nontrivial convex combination of listed contacts and zero is integral.
- Graviterra.Frontier.sector_circuit — Derive restrictions on positive integer relations between two pairs of distinct nonzero contacts from the absence of nontrivial lattice mixtures with zero.
- Graviterra.Frontier.six_placed — Under the sector law, six contacts in three dimensions admit a triple relative to which each remaining contact lies in one of three sectors.
- Graviterra.Frontier.sectors — Exclude every sector placement using the restrictions on integer relations.
- Graviterra.Frontier.contact_law — Derive the sector law from the contact configuration.
- Graviterra.Frontier.no_six — Rule out a parity configuration with six contacts in dimension three.
- Graviterra.Frontier.direct_bound — Every budget has H(3,N) ≤ 5 without a lattice-width assumption.
- Graviterra.Frontier.three_exact — At every positive budget, J(3,N) = H(3,N) = min(N+2,5).
- Graviterra.Frontier.three_constant — The greatest three-probe value is exactly five.

## Scope

This is an alternative proof of the three-probe result. It bypasses the lattice-width theorem used in the manuscript. It does not prove that theorem in its generality. The older conditional route in 04-width remains independently available. No historical priority claim is made.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

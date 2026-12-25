# Spare capacity for lists no larger than the dimension

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Let d ≥ 2, 1 ≤ k ≤ d and m > k be integers. A panel records the maximum dot product of k real profiles with each selected nonnegative integer word in dimension d. Each profile must win strictly on some word positive in every coordinate. A panel determines all maxima if every set of at most m real profiles matching its observations gives the same maxima on every word. Over all such bases of size k and determining panels, the least size is k + threshold(d,k). Here the threshold is d for k = 1 and d + 1 for 2 ≤ k ≤ d.

A complete panel requires the upper bounds on its words to imply every word bound for an arbitrary real profile. With the same strict exposure condition, completeness alone requires at least d inequalities for one profile and at least d + 1 for two or more. Negative coordinate vectors on any nonempty subset of the coordinates attain these bounds.

## Why the two costs differ

The linear map taking a profile to its scores on the measured words is injective for a complete panel. A nonzero kernel direction would allow some coordinate to grow without bound while leaving the measured scores fixed. With exactly d words the map is also surjective. Solving all measured equations at equality then gives the only possible vertex.

For the examples, take the negatives of the coordinate unit vectors indexed by a nonempty set S. Use the coordinate bounds and, for two or more profiles, one bound on the sum over S. The determining-panel minimum adds k observations to this cost.

## Compared targets

- Graviterra.Facets.basic_cost — Every complete description costs at least d inequalities, and at least d+1 in the presence of two or more irredundant profiles.
- Graviterra.Facets.sharp_example — The negative coordinate points on a given nonempty support attain the bound, with positive integral strict exposures and an explicit complete panel.
- Graviterra.Facets.spare_minima — The least panel size over bases of size k in dimension d equals k plus the inverse threshold whenever d ≥ 2, 1 ≤ k ≤ d and the capacity exceeds k.

## Scope

The determining-panel minimum ranges over sets of k real profiles, each strictly exposed by a word positive in every coordinate. It assumes d ≥ 2, 1 ≤ k ≤ d and m > k. Only the least attainable size in this range is claimed. No cyclic-polytope hypothesis is needed.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

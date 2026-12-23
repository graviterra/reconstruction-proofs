# Spare capacity for lists no larger than the dimension

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Local Palomar candidate for [One more copy. How independent tests reveal hidden generators](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf). Publication is on hold.

Projecting to the measured coordinates is injective because every coordinate is bounded above. At equality of dimensions the map is also surjective. All active equations can then be solved at once, forcing all extreme points to coincide. Coordinate bounds and one sum bound on the selected coordinates give sharp examples.

## Compared targets

- Graviterra.Facets.basic_cost — Every complete description costs at least d inequalities, and at least d+1 in the presence of two or more irredundant profiles.
- Graviterra.Facets.sharp_example — The negative coordinate points on a given nonempty support attain the bound, with positive integral strict exposures and an explicit complete panel.
- Graviterra.Facets.spare_minima — The least panel size over bases of size k in dimension d equals k plus the inverse threshold whenever 1 ≤ k ≤ d and the capacity exceeds k.

## Scope

The least size is taken over finite irredundant bases with positive integral strict wins. The parameter m may be any integer greater than k. This gives the minimum in this range without a cyclic-polytope hypothesis. It makes no claim about the maximal possible cost or the larger-list minimum.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

# Sharp spare-capacity minima with nonnegative integer profiles

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-minimum) · [Registration scope](../README.md#palomar-preflight-and-intake)

The moving polynomial evaluation is sampled at integer steps. The first crossing localizes the surplus patterns. A change to coordinates indexed by a row basis and a projective slice remove exactly that surplus. The surviving vertices yield the required complete panel. A rational linear retraction recovers rational coordinates, then one common dilation and translation give nonnegative integer profiles.

## Compared targets

- Graviterra.Sweep.sweep — An integer sweep localizes the excess active sets to a single set of d+1 rows.
- Graviterra.Sweep.transform — An integral change of coordinates keeps all valid patterns and normalizes those rows.
- Graviterra.Sweep.slopes — Choose integral slopes with the desired strict signs on external rows.
- Graviterra.Sweep.count_slice — Count the extreme points after slicing by an affine hyperplane.
- Graviterra.Sweep.region_words — Compress repeated inequalities to a single measured bound per word.
- Graviterra.Facets.improve — Every feasible point is dominated for a chosen objective by a vertex.
- Graviterra.Facets.attainment — The observed support of the vertices gives a complete panel on these words.
- Graviterra.Sweep.trim — Remove exactly the excess patterns, leaving k rational vertices with a complete panel.
- Graviterra.Facets.transfer — Transport a complete panel along a coordinate bijection.
- Graviterra.Facets.whole_basis — Translate and scale rational profiles to nonnegative integer profiles.
- Graviterra.Facets.transfer_whole — Preserve integrality under the coordinate transport.
- Graviterra.Facets.fill_gaps — Build an integral family above the dimension for every permitted measurement budget.
- Graviterra.Facets.spare_minimum — Prove the least determining cost at every spare capacity.
- Graviterra.Facets.integer_panel — Realize the inverse threshold with integral profiles, including small lists.
- Graviterra.Facets.integer_minimum — Attain the least determining cost and the exact facet count with nonnegative integer profiles.

## Scope

The proof uses a discrete sweep and an explicit affine chart. The finite determining cost is minimized over irredundant families with exactly k profiles. The measurement words have nonnegative integer coordinates. The comparison does not classify all possible intermediate facet counts.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

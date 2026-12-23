# Graviterra · Paper 1, Theorem 8

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Project](README.md) · [Paper 1 on Hexagon](https://hexagonmath.org/2612.06666v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/exchange/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/exchange.md)

The [independent statement](Challenge.lean) defines the 168 components, normalized logarithmic image size, arithmetic labels, calibrated rank, shear, cuts, rational orbit, and catalogue tests. The [solution](TetraStereo/Gaussian/Catalogue.lean) supplies the objects and proves each equivalence. The ultrafilter must contain the tails.

| Manuscript condition | Formal content |
| --- | --- |
| 1. Orbit | A single rational linear automorphism intertwines the two maps and preserves membership in every observed relation in all finite arities. |
| 2. Preservation and avoidance | `stable` requires coordinatewise preservation. `avoids` tests every observed relation and observed quotient kernel with the prescribed determination condition. |
| 3. Equality of readings | `agreement` compares the ranks after arbitrary selections of the input, output, and visible coordinates in every observed test. |
| 4. Finite integer errors | `integerTest` requires the sum of absolute errors over each finite set of strictly positive naturals to be at most the input-image rank. The criterion works on every countable rank-dense subfamily. |

## Argument

The solution uses `Seven.arithmetic_orbit` for the first three conditions and `rank_errors` for the shear's budget. In `positive_unique` each finite set of indices is shifted by one. Two readings that satisfy the budget on these positive samples must agree. The lemma `whole` encodes arbitrary unary readouts as observations and extends agreement from the catalogue by rank continuity. The unary criterion recovers every projected reading. This route does not require a candidate to be an ordinary scalar.

The port inventory lists the prior source sections in the 25 supporting modules. `Catalogue.lean` adds the positive-index argument and the explicit Gaussian formulation. The exchange involution for ordinary scalars and the countable complement are checked separately in `01-exchange`.

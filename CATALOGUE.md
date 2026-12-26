# Graviterra · Guide to the Lean projects

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra · 23 December 2026

## Deterministic games and reconstruction costs · 26 December 2026

The [twelve-note archive](research/reconstruction-games/2026-12-26/README.md) pairs the original research notes with a standalone Lean project. See the [coverage map](research/reconstruction-games/2026-12-26/COVERAGE.md), [theorem guide](research/reconstruction-games/2026-12-26/THEOREMS.md), [two kernel replays](research/reconstruction-games/2026-12-26/evidence/comparison.txt) and [verification instructions](research/reconstruction-games/2026-12-26/VERIFY.md). The [publication plan and seven reading drafts](https://github.com/graviterra/mathematics/tree/main/preprints/reconstruction-games/2026-12-26) organize these results for review. This archive has its own checksums. It adds no Palomar submissions to the inventories below.

The separate [closure rigidity project](closure-rigidity/README.md) has its own [index of 93 checked statements](closure-rigidity/THEOREMS.md). The inventories below cover the original six papers.

The [proof index](proof-index.csv) gives individual declarations, source files and hashes. The last column below links to the saved local Comparator report. The 56 registration candidates cover 692 comparison targets. The 23 supporting projects cover 42 more, including the four [Paper 4 proofs](04-strict/README.md) and the [repeated-letter translation](05-words/README.md). The initial preflight inventory preserves its original labels. See the [published series](https://github.com/graviterra/mathematics/tree/main/preprints/reconstruction/2026-12-22) and [Palomar preflight and intake](README.md#palomar-preflight-and-intake) for the distinction between a publication and a proof registration.

## 01 · Scalar exchange in the seven-reading Gaussian geometry

[Paper 1 on Hexagon](https://hexagonmath.org/2612.06666v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/exchange/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/exchange.md)

| Project | Result | Role | Targets |
|---|---|---|---:|
| [01-catalogue](01-catalogue/README.md) | [Four tests for the orbit of the Gaussian shear](01-catalogue/Challenge.lean) | candidate | [1](01-catalogue/verification/report.json) |
| [01-exchange](01-exchange/README.md) | [Scalar exchange on the seven-reading Gaussian quotient](01-exchange/Challenge.lean) | candidate | [8](01-exchange/verification/report.json) |

## 02 · Prediction and fractional degree in Gaussian rank geometry

[Paper 2 on Hexagon](https://hexagonmath.org/2612.06667v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/prediction/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/prediction.md)

| Project | Result | Role | Targets |
|---|---|---|---:|
| [02-cutoff](02-cutoff/README.md) | [Fractional degree and intrinsic readout optimization on complete rank diagrams](02-cutoff/Challenge.lean) | candidate | [5](02-cutoff/verification/report.json) |
| [02-prediction](02-prediction/README.md) | [Operational prediction and exact uncertainty within one Gaussian orbit](02-prediction/Challenge.lean) | candidate | [1](02-prediction/verification/report.json) |

## 03 · One subspace detects a hidden rational function

[Paper 3 on Hexagon](https://hexagonmath.org/2612.06668v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/probe/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/probe.md)

| Project | Result | Role | Targets |
|---|---|---|---:|
| [03-probe](03-probe/README.md) | [A single half-rank probe on the Gaussian quotient](03-probe/Challenge.lean) | candidate | [1](03-probe/verification/report.json) |

## 04 · One more copy. How independent tests reveal hidden generators

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

| Project | Result | Role | Targets |
|---|---|---|---:|
| [04-adapter](04-adapter/README.md) | [Simple top edges in the original lattice](04-adapter/Challenge.lean) | supporting | [2](04-adapter/verification/report.json) |
| [04-additive](04-additive/README.md) | [Sharp jumps of least generators under budgeted additive tests](04-additive/Challenge.lean) | candidate | [23](04-additive/verification/report.json) |
| [04-biased](04-biased/README.md) | [Independent biased blocks in a band of affordable supports](04-biased/Challenge.lean) | candidate | [17](04-biased/verification/report.json) |
| [04-bounds](04-bounds/README.md) | [Sharp maximum and two-sided panel bounds with spare capacity](04-bounds/Challenge.lean) | candidate | [16](04-bounds/verification/report.json) |
| [04-budgets](04-budgets/README.md) | [The least determining budget and decoding from any full clique](04-budgets/Challenge.lean) | candidate | [14](04-budgets/verification/report.json) |
| [04-ceiling](04-ceiling/README.md) | [The sharp first-win tradeoff and the parity ceiling](04-ceiling/Challenge.lean) | candidate | [16](04-ceiling/verification/report.json) |
| [04-cell](04-cell/README.md) | [Anchor mixtures and costs imply the cell tests](04-cell/Challenge.lean) | supporting | [5](04-cell/verification/report.json) |
| [04-census](04-census/README.md) | [Counting the enumeration and price rejections at edge indices two through six](04-census/Challenge.lean) | supporting | [2](04-census/verification/report.json) |
| [04-certificate](04-certificate/README.md) | [Disjoint pair sums and optimal point certificates](04-certificate/Challenge.lean) | candidate | [15](04-certificate/verification/report.json) |
| [04-composition](04-composition/README.md) | [Independent composition, decoding panels and first wins](04-composition/Challenge.lean) | candidate | [17](04-composition/verification/report.json) |
| [04-conclusion](04-conclusion/README.md) | [The three smooth tables and the determinant gap for fourteen contacts](04-conclusion/Challenge.lean) | candidate | [3](04-conclusion/verification/report.json) |
| [04-counts](04-counts/README.md) | [Counting the ordered smooth tops and the parity certificates](04-counts/Challenge.lean) | supporting | [2](04-counts/verification/report.json) |
| [04-cyclic](04-cyclic/README.md) | [Stability and sharp cyclic bounds for determining panels](04-cyclic/Challenge.lean) | candidate | [39](04-cyclic/verification/report.json) |
| [04-decoder](04-decoder/README.md) | [A finite decoder for numerical profiles](04-decoder/Challenge.lean) | candidate | [20](04-decoder/verification/report.json) |
| [04-drop](04-drop/README.md) | [The first drop and recovery with four probes](04-drop/Challenge.lean) | candidate | [5](04-drop/verification/report.json) |
| [04-early](04-early/README.md) | [Simultaneous next wins, normalized frequencies and affine rank](04-early/Challenge.lean) | candidate | [13](04-early/verification/report.json) |
| [04-exact](04-exact/README.md) | [Exact four-probe extrema at budgets eight through eleven](04-exact/Challenge.lean) | candidate | [9](04-exact/verification/report.json) |
| [04-extrema](04-extrema/README.md) | [Sharp margins, permanent premises and the cost of certifying a point](04-extrema/Challenge.lean) | candidate | [13](04-extrema/verification/report.json) |
| [04-facets](04-facets/README.md) | [One spare profile, the downward hull and the exact facet cost](04-facets/Challenge.lean) | candidate | [19](04-facets/verification/report.json) |
| [04-geometric](04-geometric/README.md) | [The determinant gap for simple tops through budget 29](04-geometric/Challenge.lean) | supporting | [2](04-geometric/verification/report.json) |
| [04-grids](04-grids/README.md) | [Parity transversals and the second optimum in open lattice cones](04-grids/Challenge.lean) | candidate | [22](04-grids/verification/report.json) |
| [04-height](04-height/README.md) | [Integral heights in the quotient geometry of a simple top](04-height/Challenge.lean) | candidate | [20](04-height/verification/report.json) |
| [04-index](04-index/README.md) | [The simple-top index in arbitrary integral coordinates](04-index/Challenge.lean) | candidate | [9](04-index/verification/report.json) |
| [04-interior](04-interior/README.md) | [Interior and real polar width of the first-win body](04-interior/Challenge.lean) | candidate | [19](04-interior/verification/report.json) |
| [04-joined](04-joined/README.md) | [Excluding simple tops of indices two through six in canonical coordinates](04-joined/Challenge.lean) | supporting | [1](04-joined/verification/report.json) |
| [04-limits](04-limits/README.md) | [Uniform asymptotics of minimal finite premises](04-limits/Challenge.lean) | candidate | [25](04-limits/verification/report.json) |
| [04-minimum](04-minimum/README.md) | [Sharp spare-capacity minima with nonnegative integer profiles](04-minimum/Challenge.lean) | candidate | [15](04-minimum/verification/report.json) |
| [04-natural](04-natural/README.md) | [Sharp stabilization and integer realization for two probes](04-natural/Challenge.lean) | candidate | [19](04-natural/verification/report.json) |
| [04-normalization](04-normalization/README.md) | [Smooth four-probe tops in the original count lattice](04-normalization/Challenge.lean) | candidate | [8](04-normalization/verification/report.json) |
| [04-onset](04-onset/README.md) | [Four-probe attainment at 29 and all budgets from 38](04-onset/Challenge.lean) | candidate | [7](04-onset/verification/report.json) |
| [04-optimal](04-optimal/README.md) | [Sharp minimum measurement counts in every dimension](04-optimal/Challenge.lean) | candidate | [14](04-optimal/verification/report.json) |
| [04-parity](04-parity/README.md) | [The geometric criterion for parity extremizers](04-parity/Challenge.lean) | candidate | [18](04-parity/verification/report.json) |
| [04-planar](04-planar/README.md) | [Planar forcing and determination extrema](04-planar/Challenge.lean) | candidate | [3](04-planar/verification/report.json) |
| [04-positive](04-positive/README.md) | [The exact cost of erasures in two-probe reconstruction](04-positive/Challenge.lean) | candidate | [10](04-positive/verification/report.json) |
| [04-quotient](04-quotient/README.md) | [Quotient lattice contacts and the strict determinant obstruction](04-quotient/Challenge.lean) | candidate | [17](04-quotient/verification/report.json) |
| [04-rankprice](04-rankprice/README.md) | [The exact extremum with an affine first-layer constraint](04-rankprice/Challenge.lean) | candidate | [4](04-rankprice/verification/report.json) |
| [04-realization](04-realization/README.md) | [Constructing efficient measurement panels in dimensions at least two](04-realization/Challenge.lean) | candidate | [11](04-realization/verification/report.json) |
| [04-residual](04-residual/README.md) | [Two-parity obstructions at simple four-dimensional tops](04-residual/Challenge.lean) | supporting | [2](04-residual/verification/report.json) |
| [04-residues](04-residues/README.md) | [Small cyclic lattice representatives and budget layers](04-residues/Challenge.lean) | supporting | [4](04-residues/verification/report.json) |
| [04-rigidity](04-rigidity/README.md) | [Rigidity of the first wins at even budgets](04-rigidity/Challenge.lean) | candidate | [7](04-rigidity/verification/report.json) |
| [04-seven](04-seven/README.md) | [The exact four-probe maximum at seven copies](04-seven/Challenge.lean) | candidate | [1](04-seven/verification/report.json) |
| [04-sharpbudget](04-sharpbudget/README.md) | [Two six-profile lists attain the factor of two](04-sharpbudget/Challenge.lean) | candidate | [5](04-sharpbudget/verification/report.json) |
| [04-sieve00](04-sieve00/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 1 of 12](04-sieve00/Challenge.lean) | supporting | [1](04-sieve00/verification/report.json) |
| [04-sieve01](04-sieve01/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 2 of 12](04-sieve01/Challenge.lean) | supporting | [1](04-sieve01/verification/report.json) |
| [04-sieve02](04-sieve02/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 3 of 12](04-sieve02/Challenge.lean) | supporting | [1](04-sieve02/verification/report.json) |
| [04-sieve03](04-sieve03/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 4 of 12](04-sieve03/Challenge.lean) | supporting | [1](04-sieve03/verification/report.json) |
| [04-sieve04](04-sieve04/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 5 of 12](04-sieve04/Challenge.lean) | supporting | [1](04-sieve04/verification/report.json) |
| [04-sieve05](04-sieve05/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 6 of 12](04-sieve05/Challenge.lean) | supporting | [1](04-sieve05/verification/report.json) |
| [04-sieve06](04-sieve06/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 7 of 12](04-sieve06/Challenge.lean) | supporting | [1](04-sieve06/verification/report.json) |
| [04-sieve07](04-sieve07/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 8 of 12](04-sieve07/Challenge.lean) | supporting | [1](04-sieve07/verification/report.json) |
| [04-sieve08](04-sieve08/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 9 of 12](04-sieve08/Challenge.lean) | supporting | [1](04-sieve08/verification/report.json) |
| [04-sieve09](04-sieve09/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 10 of 12](04-sieve09/Challenge.lean) | supporting | [1](04-sieve09/verification/report.json) |
| [04-sieve10](04-sieve10/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 11 of 12](04-sieve10/Challenge.lean) | supporting | [1](04-sieve10/verification/report.json) |
| [04-sieve11](04-sieve11/README.md) | [Anchor cell reduction for simple four-dimensional tops, part 12 of 12](04-sieve11/Challenge.lean) | supporting | [1](04-sieve11/verification/report.json) |
| [04-six](04-six/README.md) | [The exact four-probe maximum at six copies](04-six/Challenge.lean) | candidate | [1](04-six/verification/report.json) |
| [04-small](04-small/README.md) | [Spare capacity for lists no larger than the dimension](04-small/Challenge.lean) | candidate | [3](04-small/verification/report.json) |
| [04-small-index](04-small-index/README.md) | [Small-index superlattices of the empty four-dimensional simplex](04-small-index/Challenge.lean) | supporting | [5](04-small-index/verification/report.json) |
| [04-smooth](04-smooth/README.md) | [A sharp four-probe threshold and classification for smooth tops](04-smooth/Challenge.lean) | candidate | [19](04-smooth/verification/report.json) |
| [04-strict](04-strict/README.md) | [Three independent wins and strict integer priorities at every prefix](04-strict/Challenge.lean) | supporting | [4](04-strict/verification/report.json) |
| [04-tables](04-tables/README.md) | [Integer certificates for first-winning words](04-tables/Challenge.lean) | candidate | [19](04-tables/verification/report.json) |
| [04-three](04-three/README.md) | [A direct lattice proof for three probes](04-three/Challenge.lean) | candidate | [10](04-three/verification/report.json) |
| [04-ties](04-ties/README.md) | [Exact savings from ties in measurements of finite profile lists](04-ties/Challenge.lean) | candidate | [1](04-ties/verification/report.json) |
| [04-transport](04-transport/README.md) | [Stabilization by changes of integral cost](04-transport/Challenge.lean) | candidate | [5](04-transport/verification/report.json) |
| [04-vertices](04-vertices/README.md) | [The vertex formulation for optimal measurements](04-vertices/Challenge.lean) | candidate | [10](04-vertices/verification/report.json) |
| [04-width](04-width/README.md) | [The three-probe obstruction in two lattice planes](04-width/Challenge.lean) | candidate | [3](04-width/verification/report.json) |

## 05 · Weighted paths, joint margins and integer delay

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md)

| Project | Result | Role | Targets |
|---|---|---|---:|
| [05-charges](05-charges/README.md) | [Deterministic path orders for simultaneous hit capacities](05-charges/Challenge.lean) | candidate | [9](05-charges/verification/report.json) |
| [05-cycle](05-cycle/README.md) | [Extremal weight placements and unbounded delay ratios on odd cycles](05-cycle/Challenge.lean) | candidate | [3](05-cycle/verification/report.json) |
| [05-delay](05-delay/README.md) | [Weighted paths, optimal joint margins and integer delays](05-delay/Challenge.lean) | candidate | [8](05-delay/verification/report.json) |
| [05-forest](05-forest/README.md) | [Weighted paths, sharp halfspace bounds and simultaneous order costs on forests](05-forest/Challenge.lean) | candidate | [47](05-forest/verification/report.json) |
| [05-simultaneous](05-simultaneous/README.md) | [Simultaneous neighbor-prefix bounds on arbitrary finite graphs](05-simultaneous/Challenge.lean) | candidate | [5](05-simultaneous/verification/report.json) |
| [05-split](05-split/README.md) | [Rounding a simultaneous integer split to a priced path order](05-split/Challenge.lean) | candidate | [3](05-split/verification/report.json) |
| [05-subsets](05-subsets/README.md) | [Order bounds under finite multiplicities and the simultaneous prefix law from subset tests](05-subsets/Challenge.lean) | candidate | [4](05-subsets/verification/report.json) |
| [05-words](05-words/README.md) | [The forest theorem for words with multiplicity](05-words/Challenge.lean) | supporting | [1](05-words/verification/report.json) |

## 06 · Sharp reconstruction from tensor powers and projector moments

[Paper 6 on Hexagon](https://hexagonmath.org/2612.06671v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/tensors/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/tensors.md)

| Project | Result | Role | Targets |
|---|---|---|---:|
| [06-tensors](06-tensors/README.md) | [Sharp reconstruction from tensor powers and projector moments](06-tensors/Challenge.lean) | candidate | [53](06-tensors/verification/report.json) |

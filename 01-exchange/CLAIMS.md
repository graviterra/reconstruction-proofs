# Graviterra · Gaussian papers and Lean evidence

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · 22 December 2026

[Project](README.md) · [Paper 1 on Hexagon](https://hexagonmath.org/2612.06666v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/exchange/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/exchange.md)

The three Gaussian papers share one arithmetic quotient. In each project the independent statement gives its finite alphabets, negligible functions, quotient map, tensor shear, score cuts and arithmetic labels. Surjectivity and the kernel condition determine the quotient up to isomorphism. In the original comparisons the observation family is an existential witness containing every displayed score cut. In least_exchange it is characterized by its universal property. This distinction matters when reading the quantifiers over observed operators. Each project's verification/modules.csv identifies the source modules and the evidence recorded with the original manuscripts. The current replay and independent comparison are separate checks.

## Paper 1 · Scalar exchange

| Paper statement | Lean evidence | Scope |
|---|---|---|
| Scalar exchange | Part09, ScalarIntrinsic, Seven.main and Seven.unconditional, and the independent gaussian_exchange theorem | On the given quotient. The gap is stated as bijectivity of the operator difference in the independent statement. The rank conclusions are in ordinary_gap and Seven.main. |
| Arithmetic labels, rank and compactness | Parts03–04, HatLabel, HatMaps, HatCompact.compact_cosets, HatTable. Part10, HatComplete.dim_modular and HatRankMetric.rank_complete | Finite arities of Hat.System. |
| Separable observations, frame symmetry and shear | Parts05–09, ShearCube, ShearFrames, ShearCuts, ScalarCatalogue, ScalarObserved and ScalarOccupancy | Includes the score cuts in every finite arity. |
| Field action | Parts18–19, ShearDyadicGaussian.shear_polynomial and shearFunctions | Every nonzero polynomial acts bijectively. |
| Projected specialization and separation | Separate original projected_specialization comparison, Part11, ScalarPencil and ScalarErrors, and Part29, ScalarGaussianErrors.rank_errors and attained | The estimate includes the sharpness case. |
| Exchange on vectors | Parts00–02 and 07, ScalarLift and HatDouble.double_graphs. Part29, ScalarSevenExact.isometry and exact_exchange | Lifts to a rational involution and gives the isometry on the enlarged diagram. |
| Orbit and exceptional scalars | Part20, ScalarAllOperators, Seven.arithmetic_orbit. Part29, ScalarVectorOrbit.exact_vectors. Parts29–30, ScalarLocalApplied and ScalarLocalSelected | Includes countability, intersection and local transcendence via Selection.local_countable, visible_all and local_criterion. |

## Reading the evidence

A successful independent comparison covers the named targets in the project and its dependencies. Standalone supporting declarations are additionally checked by Lean replay. The earlier independent comparisons remain separate. The inventories name theorems by source section and short name, and their Lean namespaces may differ from the section names. This is a mathematical claim map. It gives no certificate for historical priority, exposition, peer review or publication.

## Graviterra · Additional comparisons, 23 December 2026

The quotient is specified by its surjection and kernel. The least_exchange target strengthens gaussian_exchange with the calibrated rank and the least rank-closed arithmetic diagram containing every physical cut and selector. LeastDiagram.unique and Laws.matrices give finite-arity uniqueness and the rational matrix rules. In parameter_budget the estimated domains include the closed extension by the full ordinary field. The bound is attained. The lift_correspondence theorem implements every pairing of arithmetic labels preserving the stated operations, rational equations and ranks, in particular any diagram isomorphism. The exterior_tensor comparison identifies every component with the tensor power of the exterior algebra, transports arbitrary frame matrices and intertwines both the shear and scaling operators. The padic_coordinates comparison identifies compatible residues with the 2-adic integers and their fraction field with the 2-adic field. Open questions about the exact exceptional field are outside these claims.

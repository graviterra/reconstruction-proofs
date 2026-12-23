# Scalar exchange on the seven-reading Gaussian quotient

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 1 on Hexagon](https://hexagonmath.org/2612.06666v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/exchange/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/exchange.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/01-exchange) · [Registration scope](../README.md#palomar-preflight-and-intake)

The ordinary multipliers outside the orbit of the tensor shear form a countable set. For every remaining multiplier a rational involution exchanges it with the explicit tensor shear. The involution preserves every predicate in a common family containing all the specified score cuts and commutes with the partial frame selectors. Every ordinary multiplier differs bijectively from the shear. Their centrality roles reverse in the transported arithmetic structure.

[Independent statement](Challenge.lean) · [Proof](TetraStereo/Gaussian/Exchange.lean) · [Metadata](formalization.yaml) · [Comparison](verification/README.md)

## Verification boundary

The original gaussian_exchange statement uses an existential observation family. The strengthened least_exchange specifies the least rank-closed diagram containing all physical cuts and selectors, with ranks determined by the finite labels. Its uniqueness covers every finite arity.

[Paper claim map](CLAIMS.md) · [Combined Lean kernel replay](verification/checker.log)

Challenge.lean specifies 8 comparisons. The solution is separate. See verification/report.json for the recorded comparison outcome.

The independent statement uses an explicit quotient map specified by its kernel and surjectivity. Its observation family is existential and contains every displayed frame cut. The proof chooses the paper’s observed family. The independent target states bijectivity of differences. The additional rank equalities and the choice of ultrafilter are in Seven.main and Seven.unconditional. The separate projected-specialization comparison is retained.

The [port inventory](verification/modules.csv) maps 255 original modules to named sections of 26 dependency modules. The older evidence column describes the source archive at the time of the manuscript. The current package targets Lean 4.37.1. Support files outside the selected theorem’s dependency cone do not automatically enter the three-kernel comparison.

The build package name `GraviterraExchange` is shared by the three standalone Gaussian projects. Use separate project directories and import the solution in a different Lean process from its challenge.

## Graviterra · Additional comparisons, 23 December 2026

The quotient is specified by its surjection and kernel. The least_exchange target strengthens gaussian_exchange with the calibrated rank and the least rank-closed arithmetic diagram containing every physical cut and selector. LeastDiagram.unique and Laws.matrices give finite-arity uniqueness and the rational matrix rules. In parameter_budget the estimated domains include the closed extension by the full ordinary field. The bound is attained. The lift_correspondence theorem implements every pairing of arithmetic labels preserving the stated operations, rational equations and ranks, in particular any diagram isomorphism. The exterior_tensor comparison identifies every component with the tensor power of the exterior algebra, transports arbitrary frame matrices and intertwines both the shear and scaling operators. The padic_coordinates comparison identifies compatible residues with the 2-adic integers and their fraction field with the 2-adic field. Open questions about the exact exceptional field are outside these claims.

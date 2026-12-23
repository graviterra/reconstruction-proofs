# Sharp reconstruction from tensor powers and projector moments

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 6 on Hexagon](https://hexagonmath.org/2612.06671v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/tensors/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/tensors.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/06-tensors) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Statements](Challenge.lean) · [Base development](TetraStereo/Proof.lean) · [Further proofs](TetraStereo/Paper.lean) · [Verification](verification/README.md) · [Metadata](formalization.yaml)

What can repeated observations recover when every slot uses the same hidden choice? For tensor subspaces the answer depends on the maximal alternatives. For the full moment of a random orthogonal projector the answer includes every atom and its probability, even for nested image spaces or mass at zero. The finite thresholds have explicit counterexamples at smaller orders.

## Scope and theorem map

The 53 targets in [the comparison](comparator.json) cover all four numbered theorems, both assertions of Corollary 5 and supporting results from Sections 1–7. The table uses the namespace `Graviterra.TensorDetection` for subspaces. The letter P abbreviates its nested namespace `Law.Projection`.

| Paper | Compared declarations | Mathematical content |
| --- | --- | --- |
| §1 | `fresh`, `greatest`, P.`matrixRange`, P.`nestedWeights` | Fresh choices in each slot give the power of the sum. A greatest member gives the entire record. The range identity uses the moment matrix on tensor words and positive atomic masses. Two specified settings distinguish the three known nested locations. |
| §2, Theorem 1 | `recover`, `degree_le`, `degree_eq`, `finite_recovery`, `finite_classification`, `empty_eq_zero` | A finite nonempty set of maximal members covering the family suffices. The ambient dimension can be infinite. Empty and zero families agree in positive degrees. |
| §2, sharpness and closure | `two_families`, `adjunction`, `closure`, `closure_record`, `decode_grades` | Two distinct families agree in all lower orders over every field. The adjunction gives an extensive, monotone, idempotent closure. Under the covering hypothesis the closure equals the downward closure. |
| §3, Theorem 2 | `unrestricted`, `sharpMulti`, `sharpLines` | For a nonzero target with h covering maximal members of dimensions at most d, equality in any degree at least max(h,d,d+h−2) gives equal downward closures against any rival. The lower constructions use h−1 distinct field elements when d ≥ 2 and h distinct elements when d = 1, together with the projective point at infinity. |
| §4, Theorem 3 | P.`recover`, P.`lower`, P.`massFormula`, P.`mismatch` | Moment equality descends in order. Only the target requires a finite support bound. The proof recovers individual masses using the product of all other discrepancies. The mismatch formula uses a basis diagonalizing the reference projection. |
| §4, observation model | P.`observation`, P.`response_sq`, P.`response_bounds` | Quadratic responses to unit settings are probabilities. Their expected products determine precisely the tensor moments by polarization. |
| §1, nested example | P.`nested` | For the zero projection and two known, strictly nested nonzero ranges, the proof derives both settings and shows first-moment identification. |
| §4, independent binary trials | P.`bit_bounds`, P.`response_measurable`, P.`independent_trials`, P.`conditional_mass`, P.`mixture_mass`, P.`success_iff`, P.`recover_trials` | Every conditional bit law is normalized. Every rectangular event factors. Integrating gives a probability distribution over all bit strings. All-success probabilities give exactly the operator data and recover the law. |
| §4, reading the certificate | P.`eigen_error`, P.`eigen_test`, P.`independent_mismatch`, P.`uniform_mismatch` | The proof constructs orthonormal eigenvectors for each reference projection and identifies the probability of simultaneous mismatches, conditional on the hidden projector, as the product of normalized discrepancies. |
| §4, population average | P.`average_mismatch` | Integrate the independent trials over one common hidden draw. The certificate is the uniform mean of the mixed mismatch probabilities, multiplied by the dimension to the number of slots. |
| §7, finite plane | `finite_plane` | All one-dimensional subspaces cover the plane over a finite field. Their tensor squares fail to span the square of the plane by determinant separation. |
| §5, Theorem 4 | P.`prescribed`, P.`sharpOrder`, P.`lagrangeLaws`, P.`residue_ne`, P.`residue_vanishes`, P.`residue_sign` | Two independent constructions give the lower bound. The explicit formula uses a product of slope differences. It normalizes the two signed parts separately and proves equality of moments exactly below the threshold. |
| §5, examples | P.`four_slopes`, P.`scalarLaw` | The four given slopes yield the displayed first moments and opposite second-order entries. For one coordinate the first moment suffices without any support bound. |
| §6, Corollary 5 | `finiteFamilyCriterion`, P.`finiteLawCriterion` | In finite dimension some finite initial segment determines the entire subspace record exactly for families with finitely many maximal members. Some finite initial segment identifies a law exactly for laws carried by a finite set. |
| §6, further consequences | P.`allMoments`, P.`flagLaw` | All moments determine an arbitrary Borel probability law. A block diagonal encoding recovers a law on labelled flags, allowing repeated cuts and even arbitrary labelled tuples of projectors. |
| §7 | P.`sphere`, P.`sphere_unit` | The centered rescaling lies on the Frobenius unit sphere and gives the stated inner-product identity for the discrepancy. |

## Conventions and boundaries

* The tensor space is the free module on tuples modulo the slotwise multilinearity relations. The index j of `grades` refers to the positive degree j+1. The operator moments also include order zero.
* In the projector model a symmetric idempotent is an array of real entries in a fixed orthonormal basis. A finite support bound means the measure assigns full mass to a finite set. The range formula additionally assumes positive mass at every listed atom. The proof constructs the expected operator and identifies it by its matrix.
* [Binary trials](TetraStereo/Binary.lean) constructs the finite mass function on all bit strings conditional on a shared projector. The experiment uses one hidden draw, with settings fixed for the trial. [Eigenbasis experiments](TetraStereo/Eigen.lean) constructs the diagonalizing basis and averages over all independent choices of basis indices. The normalized version assumes positive dimension.
* Historical priority and statements attributed to other authors are outside the comparison.
* The independently stated challenge uses one deliberate proof placeholder per target. The solution imports only the completed mathematical development. There are no proof placeholders in that development.

## Provenance and status

[The earlier Graviterra sources](https://github.com/graviterra/stereolib/blob/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Gaussian/TensorDetection.lean) contain 25 modules with the prefix `TensorDetection`. This package adapts them to Lean 4.37.1 and adds proofs of manuscript arguments, including the determinant bound, interpolation with a line at infinity, explicit probability laws and finite determination. The Lean evidence paragraph in the [earlier manuscript](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/tensors/article.pdf) describes that original proof set.

Michael J Reale directed the research. ChatGPT Astra and Codex agents contributed to the mathematics, Lean proofs, verification and writing. The structured author and maintainer fields identify the human contributor. The automation metadata describes the AI contributions.

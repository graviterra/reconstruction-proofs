# Graviterra · Exact savings from ties

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · 22 December 2026

[Project](README.md) · [Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

Paper 4, sections 5 through 7. [Statement](Challenge.lean) · [Proof](TetraStereo/TieResults.lean)

| Mathematical step | Lean evidence |
|---|---|
| Tie rank is real dimension of the integral words, with no restriction on the arithmetic of the profiles | The definition `Graviterra.Ties.dim` in TieRank uses the real span of integral directions. The lemma `dimension` computes its complementary space. `pick` extracts a finite separating subpanel. |
| A tied profile needs one more strict measurement at capacity | `payment_lower` and `strict_lower` in TiePayment use the perturbation theorem `Capacity.tangent`. Equality of the two complementary dimensions would produce a displacement that drops ties and fixes all strict measurements. |
| A forced profile has a singleton face | `Panels.forced_iff`, `face_point` and `face_tangent` apply even to unrestricted competing lists. `joint_lower` proves that removing the singleton row leaves a full-rank active family. |
| Complete the tied rows to a certificate | `force_row` in TieUpper adds strict words and their joint sum with the active tie words. Only the sum and the additional strict words are charged anew. |
| Decode the unforced part at capacity | `Capacity.subcapacity` restricts the triangular construction to every selected subfamily while retaining exposures against the entire basis. `slots` and `gather` implement the finite cardinality argument. |
| Two exact optima | `shared_counts` in TieCounts uses the per-profile cost d − r + 1 for forcing, and d − r + 1 if r is positive or d otherwise at capacity. Summing and adding the size of the shared selection gives the two displayed formulas in the paper. |
| Exact pair theorem | `pair_count` in TiePair selects an independent basis of all tie words, compares with the empty selection and proves the matching lower bound. |
| Empty word | `cleanDet` and `cleanJoint` show that both optima are attained by panels with no empty word. Inserting or removing zero in the set spanning a tie space cannot increase its rank. |
| Irrational switch | `Switch.test` proves absence of ties on nonempty count words, exact recovery from the two axes and the two mixed cost-three measurements, failure through cost two for a specific alternative, and the threshold of three. |
| Rational pairs | `dim_equal` and `rational_count` use ratios of opposite nonzero coordinate differentials. Every profile vanishing on all tie words is determined by its value at one fixed coordinate. The rank is d − 1, so the answer for d ≥ 4 is d + 3. |
| Finite pool | `representative` and `finite_pool` construct a single pool with at most the dimension of each exact winner class in that class. Every finite tie selection has a replacement from this pool of at most the same size, with at least each original active rank. The compared theorem also bounds both costs. |
| Worst-case counts | `maxima` and `attain_maxima` give upper bounds of kd for determination and k(d + 1) for forcing, simultaneously attained by a common family with an irrational perturbation. |
| Planar count | `two_winners`, `plane_price` and `plane` show that every planar list needs exactly 2k measurements at its own capacity. The counting proof uses neither polytope duality nor an external extremal theorem. |

## How the finite pool is built

For a fixed winner class, an integral linear combination of two words with positive coefficients has the same winners. A line of such combinations can meet a prescribed proper subspace at most once unless the entire line lies in it. Avoiding finitely many bad parameters at each step gives a list that gains as much rank as possible against every one of finitely many background subspaces.

The proof inducts on exact winner classes. For the previous classes, preserve rank against each background and its sum with the entire new class. The resulting pool is finite, so its subsets give only finitely many new backgrounds. Apply the simultaneous construction to those backgrounds and the new class. This yields the claimed replacement property without an appeal to generic polynomials.

Section 7 also asks for the best possible counts across all bases in every dimension. Those sharp lower envelopes and their cyclic-polytope realizations are outside this package.

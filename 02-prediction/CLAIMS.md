# Graviterra · Gaussian papers and Lean evidence

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · 22 December 2026

[Project](README.md) · [Paper 2 on Hexagon](https://hexagonmath.org/2612.06667v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/prediction/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/prediction.md)

The three Gaussian papers share one arithmetic quotient. In each project the independent statement gives its finite alphabets, negligible functions, quotient map, tensor shear, score cuts and arithmetic labels. Surjectivity and the kernel condition determine the quotient up to isomorphism. The observation family is an existential witness containing every displayed score cut. Its concrete construction is in the solution. This distinction matters when reading the quantifiers over observed operators. Each project's verification/modules.csv identifies the source modules and the evidence recorded with the original manuscripts. The current replay and independent comparison are separate checks.

## Paper 2 · Fractional prediction

| Paper statement | Lean evidence | Scope |
|---|---|---|
| Least prediction constant | [Part15](TetraStereo/Gaussian/Part15.lean), `control_one`, `optimal`, `rate_le`, `rate_nonneg` and `rate_bound`, transferred to [gaussian_extended](TetraStereo/Gaussian/Extended.lean) | Every arithmetic mark preserving the observations admits constant 1. Its rate is the least admissible constant, lies in [0, 1] and equals the infimum over all quotient tests. |
| Fractional degree law and optimization | Parts15–17 and 21, ScalarRealMaximum.optimal_width, ScalarRealCalibration.cutoff, ScalarSevenLaw.unique_law and Seven.marked. Independent gaussian_extended | Unique subprobability law, attained finite-width optima, onset and graph/orbit tests. MarkedLaw includes nearest graph distance and equality of scores. |
| Predictions to trajectories and exact residual rank | ScalarColumnFraction.predict_paths, ScalarRealCalibration.affine_bound, ScalarReachLimit.canonical and ScalarColumnExcess.quotient_formula | The residual identity is expressed as a difference from the avoiding mark. |
| Readout optimum | Part31, ScalarSignalPath through ScalarSignalRecovery, Signal.recovery and exact_cutoff | Uses the formal predicate Presents, with the hypotheses on the arithmetic system and observations in the theorem. |
| Gaussian orbit criterion | Part20, ScalarAllOperators.Seven.arithmetic_orbit. Part21, Seven.marked | Equivalence is for arithmetic operators. |
| Shared mixture and support classification | Parts22–24, ScalarRealTwelve.three_levels and ScalarCopiesTwelve | Shared component model with disjoint masks. |
| Integer collision and fractional separation | Part24, ScalarCopiesTwelve.collision and ScalarRealTwelve.real_separation | Two different measures with the same mass at infinity and integer readings. |
| Sharp band | Separate original sharp_band comparison, Parts32–33, ScalarRealBracket, ProbabilityMaskBand and ScalarRealWindow | Analytic feasibility and the two-share formula. |
| Full-space realization in one orbit | Parts32–35, ProbabilityMaskExact, ProbabilityMaskOrbit and ProbabilityMaskOneOrbit, Seven.one_orbit and Segment.rate_range, observation_range, calibrates and separates | Full interval on the original space. The independent comparison includes the concrete interval family, the injective reading at twelve fifths and the exact global and one-orbit ranges for bijective arithmetic marks preserving the observations and matching the specified integer gains. |

The comparison states the operational infimum over quotient tests and its onset identity. Part15 defines the operational rate as an infimum over quotient tests. Part21 uses it in the marked law. A column with n transitions has n + 1 entries. The challenge uses n + 2 entries to interpolate between lengths n + 1 and n + 2. The general rank prose in the paper must be read with the precise Hat.System, observation, linearity and admissibility hypotheses of the corresponding declarations. An arbitrary axiomatization of rank outside these systems is beyond this verification.

## Reading the evidence

A successful independent comparison covers the one named target in each new project and its dependencies. Standalone supporting declarations are additionally checked by Lean replay. The earlier independent comparisons remain separate. The inventories name theorems by source section and short name, and their Lean namespaces may differ from the section names. This is a mathematical claim map. It gives no certificate for historical priority, exposition, peer review or publication.

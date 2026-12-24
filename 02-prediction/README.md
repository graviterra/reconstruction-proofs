# Operational prediction and exact uncertainty within one Gaussian orbit

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 2 on Hexagon](https://hexagonmath.org/2612.06667v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/prediction/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/prediction.md) · [Initial preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/02-prediction) · [Registration scope](../README.md#palomar-preflight-and-intake)

For arithmetic marks preserving the observed relations, a unique measure gives optimal prediction gains at all real lengths above one and finite widths. Its lower support determines the least nonnegative constant that works for every observed quotient test. Gain at length two fixes the distance from the graph to the nearest observed relation. With integer gains equal to max(5m/6 − 2, 0), the possible rates for bijective marks form the closed interval [5/12, 1/2]. For bijective arithmetic marks that preserve the observations and have these same integer gains, we determine the full range of real readings globally and within a single orbit. A one-parameter family realizes every rate, and one reading at 12/5 recovers the parameter.

[Independent statement](Challenge.lean) · [Proof](TetraStereo/Gaussian/Extended.lean) · [Metadata](formalization.yaml) · [Comparison](verification/README.md)

## Verification boundary

This independent statement makes the least admissible rate, its infimum formula, onset, distance from the graph to the nearest observed relation, visibility and orbit tests explicit. It quantifies over an observation family containing every displayed score cut and consisting of arithmetic relations. The proof supplies the rank-closed catalogue and frame-selector family. The comparison alone does not characterize this family or certify every closure argument. The general manuscript begins with arbitrary complete ranked systems. The Lean proofs specialize to Hat.System with the stated observation, linearity, closure and admissibility hypotheses. The extension to every abstract complete ranked system is outside these statements.

[Paper claim map](CLAIMS.md) · [Kernel replay](verification/README.md)

The independent statement `Graviterra.Reconstruction.OperationalData.gaussian_extended` contains a single exercise hole. The separately built solution has no such hole. Local Comparator matched the statements, checked the axiom list and accepted the proof with Lean, NanoDa and con-ron. See the [report](verification/report.json) and the [source hashes](verification/source.sha256).

For an additive map X whose graph is arithmetic and which preserves every observed relation, [the independent statement](Challenge.lean) specifies the set `admissibleRates` of nonnegative constants that work for every observed quotient test. The rate clause has exactly the same hypotheses as the degree law. It requires no bijectivity.

The [proof](TetraStereo/Gaussian/Extended.lean) identifies this set with the constants satisfying `ScalarIteration.Controls`. It proves that 1 belongs to the set, that the rate belongs to it and is its least member, and that the rate lies in [0, 1] and equals the infimum. The zero-domain-excess case is important. The test at constant 1 already forces the hit excess to be nonpositive in that case. [Part15](TetraStereo/Gaussian/Part15.lean) uses this fact to prove attainment without dividing by zero.

In Part21, `Seven.marked` identifies the rate through the lower support of the unique law. In Part35, `Seven.one_orbit` supplies the family and the exact range theorems used in this comparison. The general finite-width readout optimization and the analytic sharp-band comparison have separate entry points in the claim map.

The [port inventory](verification/modules.csv) maps 322 original modules to named sections of 32 dependency modules. The older evidence column describes the source archive at the time of the manuscript. The current package targets Lean 4.37.1. Support files outside the selected theorem’s dependency cone do not automatically enter the three-kernel comparison.

The build package name `GraviterraExchange` is shared by the three standalone Gaussian projects. Use separate project directories and import the solution in a different Lean process from its challenge.

# Graviterra · Paper 2 claim map

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · 22 December 2026

[Project](README.md) · [Paper 2 on Hexagon](https://hexagonmath.org/2612.06667v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/prediction/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/prediction.md)

The first compared theorem is [`Graviterra.General.Reach.degree_law`](TetraStereo/Gaussian/AbstractUniversal.lean). [Challenge.lean](Challenge.lean) spells out the data, assumptions, gain, graph, quotient tests, operational infimum and scores independently of the proof. The cited proofs below live in [TetraStereo/Gaussian](TetraStereo/Gaussian). The [module inventory](verification/modules.csv) lists the entire local import closure.

## Starting hypotheses

Each arity is any finite type `I`. Relations are additive subgroups of `I → W` for an abelian group `W`. The rank function is total, but its axioms are used only on distinguished subgroups. The observations are a distinguished subfamily.

| Manuscript input | Lean input | Mathematical scope |
| --- | --- | --- |
| Strict modular rank, normalized at zero and the full space | `Rank`, `System.unit` | Strictness applies to comparable distinguished relations. The full rank equals the number of coordinates. |
| Closed diagram inside a complete rank metric | `Catalogue.complete` | Every rank-distance Cauchy sequence of observations has an observed limit. This is the consequence of ambient completeness and closedness used here. We do not need arbitrary decreasing limits to be literal intersections. |
| Arithmetic and observed closure under intersections and sums | `Rank.meet`, `Rank.join`, `Catalogue.meet`, `Catalogue.join` | These are binary operations on the actual subgroups. Zero and full subgroups are present. |
| Rational matrix images and inverse images, rank-nullity | `System.coord`, `Contrast` | Coordinates may repeat. Each coordinate selection preserves both classes by images and preimages and satisfies rank-nullity on distinguished domains. The only additional matrix needed is arithmetic pullback by `v ↦ (vᵢ, vⱼ − vₖ)`. |
| Distinguished mark graph and coordinatewise preservation | `Observes` | The binary graph is distinguished. The mark preserves each observation in every finite arity. Observation of the graph is a conclusion in the unit-mass case. |
| Avoiding reference | Final implication in `degree_law` | Only the onset identity and score estimate require a second such mark with operational rate zero. |

These are sufficient hypotheses for the paper's abstract theorem. They apply after forgetting the scalar structure of rational subspaces. We give the proof directly in this weaker additive formulation. An automatic Lean conversion of arbitrary external rational models is outside this package.

## Kernel-checked conclusions

| Claim | Corresponding files and arguments |
| --- | --- |
| Complete observed lattice and chain continuity | `AbstractMetric`, `AbstractComplete`, `AbstractLayer`. Near-minimizers of common upper rank form a Cauchy sequence. Strict modular rank identifies the limit as the least upper bound. |
| Distinguished trajectory spaces and their actual inputs | `from_graph` in `AbstractDefect`, `AbstractSystem`, `AbstractColumns`, `AbstractPhysical`. Graph projection proves rank-nullity for marked differences. The statement checks both the length-two graph and the trajectory membership formula by iterates. |
| Greatest width-one optimizer, convexity, monotonicity, one-Lipschitz bound | `AbstractTools`, `AbstractRank`, `AbstractWords`, `AbstractCurve`. For every qualifying length the largest relation attaining the optimum exists. |
| Exact maximum in every finite width | `AbstractParallel`, `AbstractLanes`, `AbstractWidth`, `AbstractPhysical`. Independent products have additive rank. `value` uses the rank of successful inputs and the prescribed fractional cost of the prefix and the whole relation. |
| Unique degree measure and detection | `AbstractLaw`, `AbstractGraph`, `AbstractUniversal`. The measure is on the real line, vanishes below one and has total mass at most one. The minimum ranges over every observed binary relation. Unit mass at degree one is equivalent to the graph being observed. |
| Operational infimum and exact onset | `AbstractQuotient`, `AbstractRate`, `AbstractTransport`. All observed quotient tests of all finite widths enter the infimum, which is attained as a bound. Saturation maps experiments to tests. The two projections of each test give a converse realization. |
| Residual identity and finite path cost | `AbstractReach`, `AbstractResidual`, `AbstractEdges`, `AbstractPrefix`. The reachable limit is constructed from the original observations. For each prefix the new final-coordinate kernel injects into the vertical space. |
| Projected score estimate | `AbstractReadout`, `AbstractTransport`. The readout-kernel restriction is constructed by observed pullback and intersection. The final theorem quantifies over every observed experiment and all coordinate selections, allowing repetitions. |

Here `n` indexes words of length `n + 2`, so the manuscript's integer part `m` is `n + 1`. The full width theorem includes empty width. The first comparison addresses the general degree-law theorem. The separate operational Gaussian package treats the model-specific constructions, operators, readings and attainable ranges.

## Section 5 · Readout optimization

The second independent target is [`Graviterra.General.Reach.Signal.readout_optimization`](TetraStereo/Gaussian/AbstractSignal.lean). It works on the same general rank diagram. The extra condition `Signal.Decreasing` says that the set-theoretic intersection of a decreasing sequence of observations is observed. The manuscript's decreasing-limit axiom and closedness of observations give this condition. The proof needs no Gaussian model or special choice of endomorphism.

The hull at Lean index `n` has `n + 1` entries. It is the literal intersection of all observed subgroups containing the output trajectories, taken jointly over every preserving additive endomorphism. This includes preservers without distinguished graphs. In a rational vector space every additive endomorphism is rational-linear. Preservers enter the hull through `Preserves`. The stronger graph hypothesis for the target and reference enters through `Observes`.

| Conclusion | Lean proof |
| --- | --- |
| Least observed hull and independence of presentation | `AbstractHull`, `AbstractHistory`, `AbstractSignal`. Equal responses on preserving maps give the same hull at each length and the same cost. |
| Cost between zero and the input rank | `AbstractMarginal`, `AbstractWitness`, `AbstractExpense`. The shifted residual on witness histories lands in the preceding hull. Every admitted reference trajectory begins in the original witness kernel. Subtracting the histories invisible to the readout leaves one initial input charge. |
| Decreasing increments with limit equal to the reference score | `AbstractExpense`, `AbstractTerminal`. Each extra rank is at least the reference score. The excess converges to the intrinsic cost. |
| Terminal cost and eventual linearity | `AbstractTerminal`. For every consecutive test with the first entry as readout, the cost is already attained at the prefix length. The same excess persists at every larger length. |
| Exact maximum and attainment | `AbstractRecovery`, `AbstractSignal`. For every real argument at least one and every finite output width, the readout maximum equals the trajectory maximum. A single maximizing trajectory relation attains both by its first-entry readout. |

The common scalar in the second comparison is fixed by the trajectory maximum at width one, the same maximum characterizing the curve in the degree law. Neither the set of available experiments nor the definition of their cost depends on the argument of the curve.

## Graviterra · Additional comparisons, 23 December 2026

RationalExperiments derives the contrast pullback and decreasing-intersection rule from rational matrix closure and literal limits for decreasing arithmetic sequences. For arbitrary rational matrices B, A, L it realizes the entire response family by one coordinate experiment, preserving the charged input subgroup exactly. The projected bound holds simultaneously for those tests with the optimizing degree curve and an avoiding reference. The ambient additive rank system remains a hypothesis.

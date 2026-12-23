# Fractional degree and intrinsic readout optimization on complete rank diagrams

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 2 on Hexagon](https://hexagonmath.org/2612.06667v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/prediction/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/prediction.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/02-cutoff) · [Registration scope](../README.md#palomar-preflight-and-intake)

For every complete rank diagram satisfying the stated closure rules, the fractional prediction curve has a largest optimizing unary relation, scales exactly by finite width and admits a unique hinge representation by a subprobability on degrees at least one. The theorem gives the distance from the graph to the nearest observed relation and detects observed graphs by unit mass at one. With an avoiding reference it identifies the exact zero interval using the infimum over every observed quotient test, and it bounds every projected score difference. Under the decreasing-intersection condition, the observed hull of every response history defines an intrinsic cost. The optimal net readout gain equals the trajectory maximum, with a first-entry readout attaining both.

[Independent statements](Challenge.lean) · [Degree proof](TetraStereo/Gaussian/AbstractUniversal.lean) · [Readout proof](TetraStereo/Gaussian/AbstractSignal.lean) · [Metadata](formalization.yaml) · [Comparison](verification/README.md)

## Verification boundary

The proof uses additive subgroups of finite powers. It requires strict modular rank on distinguished relations, normalized full rank, coordinate closure and coordinate rank-nullity, and closure under a special family of arithmetic matrix pullbacks. The observed subfamily is complete for rank distance. These hypotheses use the consequences of the rational-system axioms needed for the proof. In particular arithmetic pullback by the two outputs vᵢ and vⱼ − vₖ suffices in addition to coordinate selections. The marked difference maps, finite product ranks, trajectory spaces, path estimates and quotient coverage are derived. The final two conclusions of the degree law require a preserving reference mark whose quotient rate is zero. The proof is independent of the Gaussian realization. A separate package treats that application. The readout theorem also assumes that decreasing sequences of observations have observed set-theoretic intersections. This follows in the paper from the decreasing-limit axiom and closedness. The hull takes all preserving additive endomorphisms, which are rational-linear on rational vector spaces. It includes preservers without arithmetic graphs.

[Kernel replay](verification/checker.log) · [Module map](verification/modules.csv) · [Claims and hypotheses](CLAIMS.md)

Challenge.lean specifies 5 comparisons. The solution is separate. See verification/report.json for the recorded comparison outcome.

Every observed quotient test is represented by the two projections of the relation itself. Conversely, the reachable subspace of each coordinate experiment determines a quotient test. This correspondence is why the rate in the theorem ranges over all observed quotient relations. The infimum is attained as a common upper bound on their success ratios.

For a quotient test, the rank of each new path coordinate costs at most the vertical rank. Conversely, the reachable part of a unary experiment retains every successful reference trajectory and the final fibre. The two estimates identify the exact zero interval. For an arbitrary projected score the difference between marks equals the difference of two nonnegative quotient excesses, one on the original experiment and the other on the readout kernel.

For the intrinsic cost, consider an entire history of witnesses before applying the readout. Its shifted residual belongs to the preceding history hull. Each additional entry therefore costs at most the reference kernel rank. Histories invisible to the readout remove the repeated hidden cost. The maximum is attained by recording just the first entry of a maximizing trajectory test.

The proof imports only the pinned Mathlib closure. The general order-optimization and measure lemmas in AbstractTools are adapted from the earlier Graviterra archive listed in the metadata. The succeeding abstract lattice, propagation, trajectory, width and graph arguments are new Lean developments in this project.

Use separate project directories for the standalone Graviterra projects. Their build package name is shared. Challenge and Solution are intended to be loaded separately.

## Graviterra · Additional comparisons, 23 December 2026

RationalExperiments derives the contrast pullback and decreasing-intersection rule from rational matrix closure and literal limits for decreasing arithmetic sequences. For arbitrary rational matrices B, A, L it realizes the entire response family by one coordinate experiment, preserving the charged input subgroup exactly. The projected bound holds simultaneously for those tests with the optimizing degree curve and an avoiding reference. The ambient additive rank system remains a hypothesis.

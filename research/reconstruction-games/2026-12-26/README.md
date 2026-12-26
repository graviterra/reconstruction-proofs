# Graviterra · Reconstruction, integer costs and deterministic games

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra · 26 December 2026 UTC

[Proof map for the twelve notes](COVERAGE.md) · [Review and resolutions](REVIEW.md) · [Verification record](VERIFY.md) · [Theorem finder](THEOREMS.md) · [Bibliography](REFERENCES.md)

## The common mathematical object

A column describes how one probe can compare a target to several rivals under the observed one-probe closure. With a normalized favorable gap and a cap on losses, the worst comparison matrix is $G(r)=P-rN$, where $P$ and $N$ are disjoint zero-one matrices. Three questions about this matrix connect the notes.

* What does the closure force? The columns determine exactly which repeated observations can guarantee a win.
* What is the price? Minimize the sum of nonnegative integer counts subject to $G(r)z≥\mathbf 1$. Near a finite positive threshold the order of growth is a charged-round count. Integer rounding can change even the leading coefficient.
* What is the corresponding game? At a positive threshold $r$ the change of variables $θ=r/(1+r)$ gives the centered binary terminal-payoff matrix up to scale. A construction for every algebraic interior $θ$ simultaneously controls strategies, rank, absorption, field generation and separation.

## Main entry points

| Question | Where to look |
| --- | --- |
| Can a single binary game meet every guarantee? | [Game proof map](Game-map.md), [binary_game](lean/TetraStereo/BinaryTheorem.lean) |
| Which sizes and patterns are possible? | [Action counts and masks](Small-map.md), [deterministic_values](lean/TetraStereo/GameUniform.lean) |
| How much arithmetic precision is needed? | [bit_price](lean/TetraStereo/PrecisionBits.lean), [contrast_all](lean/TetraStereo/ContrastAll.lean) |
| Which thresholds, leading constants and sharp errors occur? | [Finite thresholds](Threshold-map.md), [effective_search](lean/TetraStereo/AsymptoticEffective.lean), [sharp_spectrum](lean/TetraStereo/AsymptoticSpectrum.lean) |
| Why does the integer optimum matter? | [The four-leaf ratio and nonsquare cases](lean/TetraStereo/HubClosure.lean) |
| Which rankings isolate a ray and which profiles govern unbounded release? | [Isolation and infinite thresholds](Ordinal-map.md) |
| How do the other reconstructions work? | [Joint spectra, hidden rivals and blocks](lean/TetraStereo/Closure-review.md), [spectral extremizers](Spectral-review.md) |

## Reading the evidence

The [twelve source notes](notes/README.md) and their original checksums are preserved verbatim. The [current coverage map](COVERAGE.md) supersedes the historical status text. This is a standalone Lean project. No change to the previous proof bundle is needed.

Two builds and two LeanChecker replays cover the same 460 modules. The axiom audit covers all 6,336 local mathematical declarations, including 4,827 theorem constants with generated proofs counted. [Verify the archive or repeat the builds](VERIFY.md). Use the [module catalog](lean/TetraStereo/MODULE_INDEX.md) for navigation and the [declaration ledger](evidence/release/modules.tsv) for source hashes.

The mathematical proofs use alternative arguments in places. Experiments, publication history and priority are separate from kernel verification. The [prior-work audit](LITERATURE.md) and [earlier mathematical advances](ADVANCES.md) retain their dates. This bundle makes no claim of external human review, Palomar registration or Hexagon publication.

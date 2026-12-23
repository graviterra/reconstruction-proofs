# Natural score tables and permanent domination

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-natural) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Statements](Challenge.lean) · [Proofs](TetraStereo/Natural.lean) · [Verification](verification/README.md)

These five results concern the score tables used in the finite and permanent premise problems.

* `natural` chooses a common scale from the positive margins on a finite grid. Rounding down each scaled gain and subtracting one makes every root tie a strict loss while preserving every strict root win and loss. A separate translation in each probe gives nonnegative integer scores.
* `realize` applies this construction through budget N+1. Each deletion witness becomes a strict private win for its rival. Every prescribed root win of length N+1 survives.
* `permanent` and `domination` show that a nonempty family blocks the root on every positive-length word exactly when some convex combination of the rival score rows dominates the root in each coordinate. A separating functional in the converse direction gives a nonnegative real test. Rounding a sufficiently large multiple gives an integer witness.
* `stabilize` gives one finite threshold after which all dependencies of a fixed finite score table are permanent. The choice of threshold is simultaneous across all labels and all subsets of the table.

The integer approximation preserves the indicated comparisons with the root. No statement about the relative order of every pair of rivals is required. Supporting definitions and proofs are shared with the Graviterra uniform-size package.

The authors used AI assistance in developing and checking the proofs. Verification records local kernel checks.

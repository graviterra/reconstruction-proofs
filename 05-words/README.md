# The forest theorem for words with multiplicity

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-words) · [Registration scope](../README.md#palomar-preflight-and-intake)

The proof expands each column into its occurrences, proves that selecting occurrences is equivalent to selecting a subword and transfers the whole forest result back to the original counts. The adapted MIT-licensed fixed point proof and attribution appear in TetraStereo/Kakutani.lean.

## Compared targets

- Graviterra.Delay.forest_word — An actual word with integer multiplicities gives the least positive subword sizes, a simultaneous order law satisfying the expectation bounds and a supported order meeting each requested price bound.

## Scope

The positive-weight graph is a forest in the sense that every edge has a separating cut with no other crossing edge. Orders have injective natural ranks. The recurrence is asserted on positive-mass samples. This theorem concerns the forest case.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

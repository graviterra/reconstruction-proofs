# Positive lengths for finite determining panels

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-positive) · [Registration scope](../README.md#palomar-preflight-and-intake)

Sections 5–8 use two conventions for count words. For any genuine envelope on a finite nonempty probe set, the two conventions give exactly the same attainable cardinalities for all three panel problems.

## Compared targets

- Graviterra.Panel.replace_empty — Replace the empty word by a fresh positive word while preserving cardinality.
- Graviterra.Panel.transfer — Transfer readings for indexed and finite-set rivals, including empty rivals.
- Graviterra.Panel.ordinary_panels — Equivalence at each size for ordinary determining panels.
- Graviterra.Panel.forcing_panels — Equivalence at each size for panels forcing every profile.
- Graviterra.Panel.spare_panels — Equivalence at each size for the determination of the whole envelope under any competitor bound.

## Scope

The new word may exceed a previously chosen length. This result applies to the unrestricted length problems only.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

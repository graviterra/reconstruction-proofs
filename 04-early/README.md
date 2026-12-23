# Graviterra · Simultaneous next wins, normalized frequencies and affine rank

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-early) · [Registration scope](../README.md#palomar-preflight-and-intake)

At every budget N strictly below the number of probes, one extremal table of nonnegative integer scores gives the root all uniform wins on N+1 distinct probes. Every rival has a private strict win on the old grid. The maximum equals the greatest size of an empty set of normalized frequencies. A nonempty first winning layer has linear rank exactly one more than its affine dimension, with the corresponding sharp upper inequality. A single probe permits one blocker and no disappearance at any positive budget.

Sections 11, 12, 16 and 22. Normalized discrete Helly formulation, simultaneous strict wins, affine rank penalty and the one-probe extremum.

Each old word is assigned a row boosted on missing probes, then redundant rows are removed. The normalization uses barycentric emptiness and also proves the intersection criterion for the real convex hull. The one-probe statement concerns positive budgets. This package supplements the separate proofs of the general bounds.

## Named statements

- [Graviterra.Uniform.simultaneous_extension](TetraStereo/AllWins.lean)
- [Graviterra.Uniform.maximum_attained](TetraStereo/AllWins.lean)
- [Graviterra.Uniform.simultaneous_natural](TetraStereo/AllWins.lean)
- [Graviterra.Uniform.single_probe_permanent](TetraStereo/AllWins.lean)
- [Graviterra.Uniform.single_probe_exact](TetraStereo/AllWins.lean)
- [Graviterra.Uniform.mass_rank](TetraStereo/Affine.lean)
- [Graviterra.Uniform.winning_layer](TetraStereo/Affine.lean)
- [Graviterra.Uniform.affine_penalty](TetraStereo/Affine.lean)
- [Graviterra.Uniform.frequency_normalized](TetraStereo/Frequency.lean)
- [Graviterra.Uniform.frequency_score](TetraStereo/Frequency.lean)
- [Graviterra.Uniform.normalize_iff](TetraStereo/Frequency.lean)
- [Graviterra.Uniform.frequency_hull](TetraStereo/Frequency.lean)
- [Graviterra.Uniform.frequency_maximum](TetraStereo/Frequency.lean)

See [Challenge](Challenge.lean), the [solution imports](Solution.lean) and [metadata](formalization.yaml).

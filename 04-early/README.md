# Graviterra · Simultaneous next wins, normalized frequencies and affine rank

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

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

See [Challenge](Challenge.lean), the [solution imports](Solution.lean) and [metadata](formalization.yaml). No registration or external review is claimed.

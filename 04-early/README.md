# Graviterra · Simultaneous next wins, normalized frequencies and affine rank

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight configuration](comparator.json) · [Registration scope](../README.md#palomar-preflight-and-intake)

For 1 ≤ N < d, a single extremal integer score table gives the root every uniform win on N+1 distinct probes, while each rival has a private strict win through N. The maximum minimal premise size equals the largest barycentrically empty family of normalized frequencies. Whenever a convex combination produces any frequency available through budget N, exactly one index must have positive weight. A nonempty first winning layer has linear rank one more than its affine dimension, giving the corresponding bound on rivals. The one-probe case is treated separately.

Sections 11, 12, 16 and 22. Normalized discrete Helly formulation, simultaneous strict wins, affine rank penalty and the one-probe extremum.

Each old word is assigned a row boosted on missing probes, then redundant rows are removed. Normalize a nonzero count vector by its cost to obtain a frequency. In `frequency_maximum`, barycentric emptiness means that every convex combination of the selected frequencies which equals any available frequency has exactly one positive weight. This applies even when the combination equals one of the selected points.

The resulting convex hull contains no additional available frequencies, as `frequency_hull` proves. Checking for additional points alone would miss selected points that are mixtures of other selected points. With two probes at budget two, the two unit frequencies and their midpoint exhaust the grid. Their midpoint is already the half-and-half mixture of the endpoints, so the triple fails barycentric emptiness. The one-probe statement concerns positive budgets. This package supplements the separate proofs of the general bounds.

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

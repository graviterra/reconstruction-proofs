# Graviterra · The exact extremum with an affine first-layer constraint

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-rankprice) · [Registration scope](../README.md#palomar-preflight-and-intake)

At every even budget N at least 2(d−1), with d at least two, the greatest number of indispensable rivals whose first winning layer has affine dimension at least d−2 is 2^d−d. For six probes at budget ten this number is 58.

Sections 16–19. The affine extremum stated as an attained greatest element, including its six-probe specialization.

First wins are measured by their real count vectors. Their affine dimension is the dimension of the direction of their affine span. The lower bound uses the signed two-layer construction converted to natural counts. The maximum without the rank requirement is a separate question.

## Named statements

- [Graviterra.RankPrice.upper_bound](TetraStereo/RankPrice.lean)
- [Graviterra.RankPrice.attained](TetraStereo/RankPrice.lean)
- [Graviterra.RankPrice.affine_optimum](TetraStereo/RankPrice.lean)
- [Graviterra.RankPrice.six_probe_affine](TetraStereo/RankPrice.lean)

See [Challenge](Challenge.lean), the [solution imports](Solution.lean) and [metadata](formalization.yaml).

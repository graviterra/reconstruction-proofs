# Exact savings from ties in measurements of finite profile lists

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-ties) · [Registration scope](../README.md#palomar-preflight-and-intake)

We determine the smallest number of observed maxima required to recover two indispensable real profiles against competing lists of size at most two. If the nonnegative integer tie words have real span of rank r, the minimum is min(2d, 2d − r + 2). For any indispensable finite family in dimension at least two, the two optimal panel counts are exact minima over finite selections of multiply won words. A single finite pool suffices, with at most the rank of each exact winner class in that class. We also prove the irrational-switch example, the rational pair formula, the simultaneous worst-case bounds and the exact planar count at capacity. The two tasks are forcing every true profile without a competitor size bound and determining the list at its original capacity.

[Independent statement](Challenge.lean) · [Proof](TetraStereo/TieResults.lean) · [Metadata](formalization.yaml) · [Comparison](verification/README.md)

## Verification boundary

The words are nonnegative integer count vectors. The optimizing panels omit zero. The definition of a shared selection permits the zero word, which contributes no rank. The hypotheses give the actual maxima on all words and a strict exposure for each true profile. The conclusion uses arbitrary finite lists of real profiles, including repeated profiles. This comparison covers the two sharp measurement formulas in sections 5 and 6. It includes the rational specialization and a finite pool dominating all selections in cost and active rank. Section 7 is covered for the maximum of both counts and the universal planar determination count. We check the four observations and exact budget threshold for the irrational switch. The sharp lower envelopes over all bases in general dimensions and their polyhedral constructions are outside this comparison.

[Kernel replay](verification/checker.log) · [Module map](verification/modules.csv) · [Claims and hypotheses](CLAIMS.md)

The independent statement `Graviterra.Ties.measurement_counts` contains a single exercise hole. The separately built solution has no such hole. Local Comparator matched the statements, checked the axiom list and accepted the proof with Lean, NanoDa and con-ron. See the [report](verification/report.json) and the [source hashes](verification/source.sha256).

The core of the count is the strict-measurement cost. If a profile wins shared observations of rank r, a forcing certificate uses d − r strict measurements and one final sum. At capacity, a profile without ties can instead use d strict measurements. Every shared observation is charged once across the entire panel.

This project adapts the Graviterra composition package’s Capacity module to prove simultaneous decoding on every subfamily. It also includes the original Panels module. Use a separate directory when building the standalone package.

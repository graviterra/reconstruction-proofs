# Sharp maximum and two-sided panel bounds with spare capacity

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight configuration](comparator.json) · [Registration scope](../README.md#palomar-preflight-and-intake)

For k > 0 profiles in dimension d ≥ 2, each strictly exposed by a positive integral direction, consider determining panels against competitors with up to m > k profiles. When a finite panel exists, its least size lies between k plus the inverse cyclic facet threshold and k plus the cyclic facet count on k+d vertices minus one. Integer profiles attain the upper bound. In the plane the sharp minimum is 2k+1. The polar argument uses a base point with strictly positive slack. The facet count requires every facet to admit a supporting equality in a nonnegative integral direction.

## Assumptions and bounds

A measurement word p is a nonnegative integer vector. Its value H(p) is the maximum dot product with a profile. The least panel size counts words, regardless of their lengths. For k strictly exposed profiles and capacity m > k, write F(d,p) for the cyclic facet count and t for the least p ≥ d with F(d,p) ≥ k+1. The compared inequality is

$$
k+t \le n \le k+F(d,k+d)-1.
$$

Here n is the smallest size of a finite determining panel, when one exists. The upper endpoint is attained, and the least possible n in dimension two is 2k+1.

The base point z in `polar_vertices` and `panel_hull` must satisfy $H(p)-\langle z,p\rangle>0$ for every nonzero word p. This slack is the denominator in the normalization. The converse results `needed_below` and `enclose` use the stronger condition $z_j<a_j$ in every coordinate j for every profile a. For the count of actual facets, each facet must be the equality set of a supporting inequality in a natural-word direction. Exposure of each profile alone does not provide those directions.

## Compared targets

- Graviterra.LinearBound.real_bound — Bound the vertices of any system of finitely many real halfspaces.
- Graviterra.Facets.Polar.polar_vertices — An essential panel yields distinct polar vertices in addition to zero.
- Graviterra.Facets.Polar.panel_hull — A complete panel and the origin generate the polar after normalization.
- Graviterra.Facets.Polar.needed_below — Every nonzero polar vertex comes from a measured word.
- Graviterra.Facets.Polar.enclose — Covering all nonzero polar vertices suffices for completeness.
- Graviterra.Facets.bounds — Bound an essential panel from both sides.
- Graviterra.Facets.facet_interval — Bound the number of facets when every facet is cut out by a supporting equality in a natural-word direction.
- Graviterra.Facets.panel_interval — Bound the least finite determining cost.
- Graviterra.Facets.dual_bound — Apply the halfspace bound to the polar.
- Graviterra.Facets.mandatory — Equality at the upper count forces the full irredundant list.
- Graviterra.Facets.attain — Realize the complete polar vertex count on a moment construction.
- Graviterra.Facets.attain_integral — Realize that count with positive integer profiles.
- Graviterra.Facets.integral_max — These integer families attain the largest allowed least cost.
- Graviterra.Facets.spare_maximum — The greatest finite optimal cost is k + F_d(k+d) − 1.
- Graviterra.Facets.hundred_profiles — With 100 positive integer profiles in dimension four at capacity 101, the minimum can be exactly 5,351.
- Graviterra.Facets.spare_plane — The sharp minimum in the plane is 2k+1 for every positive k.

## Scope

The maximum ranges over irredundant bases that admit a finite determining panel, for every competitor bound m exceeding the basis size. The minimum in general dimensions requires its own attainment argument. Irrational obstructions are treated in a separate project.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

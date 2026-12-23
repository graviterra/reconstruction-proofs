# Sharp maximum and two-sided panel bounds with spare capacity

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Local Palomar candidate for [One more copy. How independent tests reveal hidden generators](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf). Publication is on hold.

Independent polynomial counting gives a bound for real halfspaces. Normalized essential rows and the origin are polar vertices. The converse follows by maximizing on the compact polar. The integer moment example attains the upper bound and the exact spare-capacity panel cost.

## Compared targets

- Graviterra.LinearBound.real_bound — Bound the vertices of any system of finitely many real halfspaces.
- Graviterra.Facets.Polar.polar_vertices — An essential panel yields distinct polar vertices in addition to zero.
- Graviterra.Facets.Polar.panel_hull — A complete panel and the origin generate the polar after normalization.
- Graviterra.Facets.Polar.needed_below — Every nonzero polar vertex comes from a measured word.
- Graviterra.Facets.Polar.enclose — Covering all nonzero polar vertices suffices for completeness.
- Graviterra.Facets.bounds — Bound an essential panel from both sides.
- Graviterra.Facets.facet_interval — Bound the actual number of facets.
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

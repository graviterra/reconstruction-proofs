# One spare profile, the downward hull and the exact facet cost

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-facets) · [Registration scope](../README.md#palomar-preflight-and-intake)

The count inequalities define the downward convex hull of the observed profiles. Each extreme point admits a positive integral strict win. We prove the exact facet and coordinate tests for a panel, including the case when no finite panel works. The proof of sufficiency follows a ray to the boundary, extends the boundary face to a maximal proper face, and obtains a violated measurement from that facet.

## Compared targets

- Graviterra.Facets.remove_strict — A strict winning row supported on two or more coordinates is redundant for the feasible region.
- Graviterra.Facets.upper — One full-support strict win per profile suffices in addition to any description of the region.
- Graviterra.Facets.lower — Every determining panel has a subpanel defining the feasible region after at least k rows are removed.
- Graviterra.Facets.sharp — At every budget, complete determination is equivalent to a description of the region using k fewer rows.
- Graviterra.Facets.reduce — Reduce any finite description to an irredundant one.
- Graviterra.Facets.indexed — The facets are precisely the contact sets of the indispensable rows of an irredundant description.
- Graviterra.Facets.finite_facets — The number of facets is finite and equals the size of any irredundant description.
- Graviterra.Facets.facet_cost — The least determining budget is f + k, for f facets and k indispensable profiles.
- Graviterra.Facets.all_facets — A panel describes the region if and only if its rows include every facet.
- Graviterra.Facets.downward — The feasible region is precisely the set of vectors dominated by some member of the convex hull of the profiles.
- Graviterra.Facets.vertices_subset — Every extreme point is a profile, even if the list contains redundant profiles.
- Graviterra.Facets.vertices — For irredundant profiles with positive strict exposures the extreme points are exactly the original list.
- Graviterra.Facets.extend_face — Every proper nonempty face lies in a facet.
- Graviterra.Facets.facets_iff — An arbitrary panel describes the region if and only if its rows include every facet, with no previous finite presentation assumed.
- Graviterra.Facets.spare_facets — The exact panel criterion at spare capacity combines all facets with strict wins covering the required coordinate subsets.
- Graviterra.Facets.cuts_finite — Only finitely many distinct contact sets occur among all integral words.
- Graviterra.Facets.panel_iff_normals — A finite integral presentation exists exactly when every facet is exposed by an integral count vector.
- Graviterra.Facets.exact_price — A determining panel of size at most n exists if and only if all facets admit integral normals and f + k is at most n.
- Graviterra.Facets.expose_vertex — Every vertex has a strictly positive integral exposing word, also in the presence of redundant profiles.

## Scope

A facet means a maximal nonempty proper face with the open-segment definition. An integral normal means that the entire facet is the contact set of a nonnegative integer word. The earlier all_facets and facet_cost have a finite-presentation hypothesis. The new facets_iff, spare_facets, panel_iff_normals and exact_price discharge that prerequisite. The numerical count requires dimension at least two, spare capacity and irredundant profiles with positive strict exposures. The global extrema across all bases are outside this comparison.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

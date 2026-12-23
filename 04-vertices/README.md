# The vertex formulation for optimal measurements

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-vertices) · [Registration scope](../README.md#palomar-preflight-and-intake)

The proof passes from measured words to actual extreme points of halfspace intersections and recovers both exact optimization formulas. It constructs small attaining examples and proves both minima in the range 1 ≤ k ≤ d. The general reduction checks all the optimization steps including tightening the right sides, selecting strict words and comparing successive costs.

## Compared targets

- Graviterra.Ties.rank_iff — The desired profiles are extreme points of the measured intersection exactly when their active word spans have full dimension.
- Graviterra.Ties.forcing_vertices — Forcing the k true profiles against all finite lists costs k plus the least number of inequalities making them vertices.
- Graviterra.Ties.recovery_vertices — Determination at capacity k minimizes the vertex cost over subsets S plus |S| and d times the number outside S.
- Graviterra.Ties.envelope_bounds — A lower bound for the vertex problem transfers to both measurement problems if its successive increments are at most one.
- Graviterra.Ties.tighten — Tightening to observed maxima preserves all selected vertices and yields strict exposure by integral words.
- Graviterra.Ties.envelope_reduction — Under a matching geometric bound and construction the two displayed lower envelopes hold over all irredundant bases.
- Graviterra.Ties.base_bound — One vertex costs at least d inequalities. Two or more cost at least d+1.
- Graviterra.Ties.base_examples — Coordinate cuts and one additional inequality realize the required vertices whenever the list size does not exceed the dimension.
- Graviterra.Ties.small_minima — The lower envelopes in Section 7 hold unconditionally for 1 ≤ k ≤ d, d ≥ 2.
- Graviterra.Ties.cyclic_reduction — The general formula reduces to the cyclic bound on the number of vertices and the existence of suitable integral halfspaces for k > d.

## Scope

The finite word panels may include zero. This vacuous measurement can be removed as in the tie project. The small-list theorem assumes no polytope classification. The last theorem is conditional on the geometric vertex bound and realization displayed in Challenge.lean. The numerical cyclic formula is a definition in this proof. Neither the general upper bound theorem for polytopes nor the required realizations are established here.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

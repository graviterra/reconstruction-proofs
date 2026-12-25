# The vertex formulation for optimal measurements

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Take k ≥ 1 real profiles in dimension d ≥ 2, each winning strictly on some nonnegative integer word. A panel records the maximum dot product at each selected word. Let v(S) be the least panel size making the profiles in S vertices of the intersection of the measured upper halfspaces. A panel makes those profiles vertices exactly when the active words at each selected profile span the full space.

Forcing every profile to occur in any finite matching list costs k + v(all). Determining the list up to permutation among lists of size at most k costs the minimum of v(S) + |S| + (k − |S|)d over all subsets S. If b(t) bounds the cost of t vertices from below and b(t+1) ≤ b(t)+1 for t ≥ 1, the corresponding lower bounds are k + b(k) and min(kd, k + b(k)). A matching construction gives sharp minima over profiles by tightening the bounds to the observed maxima.

For 1 ≤ k ≤ d, the respective minima are k + p and min(kd, k + p), where p = d for k = 1 and p = d + 1 otherwise. Coordinate examples attain the geometric bound. For k > d the same formulas with p = threshold(d,k) are conditional on a cyclic vertex bound and a matching realization by halfspaces with nonnegative integer normals. The bound requires t + 1 ≤ F(d,p) for every selection of t ≥ 2 vertices in an intersection of p such halfspaces. Here threshold(d,k) is the least p ≥ d for which the cyclic facet count F(d,p) is at least k + 1.

## How the reduction works

Each word w imposes the inequality that a candidate profile’s score on w is at most the observed maximum. The inequality is active at a profile if it attains equality there. The empty subset costs zero, so the recovery formula always permits the choice of kd measurements.

The cyclic reduction assumes that any t ≥ 2 selected vertices cut out by p such inequalities satisfy t + 1 ≤ F(d,p). For k > d it also assumes a construction of k distinct vertices within the threshold. The proof tightens the right sides to actual maxima while retaining these vertices and giving each profile a strict win. The geometric hypotheses are separate from the unconditional small-list calculation.

## Compared targets

- Graviterra.Ties.rank_iff — The desired profiles are extreme points of the measured intersection exactly when their active word spans have full dimension.
- Graviterra.Ties.forcing_vertices — Forcing the k true profiles against all finite lists costs k plus the least number of inequalities making them vertices.
- Graviterra.Ties.recovery_vertices — Determination at capacity k minimizes the vertex cost over subsets S plus |S| and d times the number outside S.
- Graviterra.Ties.envelope_bounds — A lower bound for the vertex problem transfers to both measurement problems if its successive increments are at most one.
- Graviterra.Ties.tighten — Tightening to observed maxima preserves all selected vertices and yields strict exposure by integral words.
- Graviterra.Ties.envelope_reduction — Under a geometric bound with successive increases at most one and a matching construction the two displayed lower envelopes hold over all irredundant bases.
- Graviterra.Ties.base_bound — One vertex costs at least d inequalities. Two or more cost at least d+1.
- Graviterra.Ties.base_examples — Coordinate cuts and at most one additional inequality realize the required vertices whenever the list size does not exceed the dimension.
- Graviterra.Ties.small_minima — The lower envelopes in Section 7 hold unconditionally for 1 ≤ k ≤ d, d ≥ 2.
- Graviterra.Ties.cyclic_reduction — The general formula reduces to the cyclic bound on the number of vertices and the existence of suitable integral halfspaces for k > d.

## Scope

The finite word panels may include zero. This vacuous measurement can be removed as in the tie project. The small-list theorem assumes no polytope classification. The last theorem is conditional on the geometric vertex bound and realization displayed in Challenge.lean. The numerical cyclic formula is a definition in this proof. Neither the general upper bound theorem for polytopes nor the required realizations are established here.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

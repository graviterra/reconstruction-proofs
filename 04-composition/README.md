# Independent composition, decoding panels and first wins

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight configuration](comparator.json) · [Registration scope](../README.md#palomar-preflight-and-intake)

Independent tests characterize finite convex geometries and recover their least generators. A pairing argument decodes exposed rows from maxima at doubled cost. The factor of two is sharp. For every integer n ≥ 12, two four-coordinate lists each have strict wins and full spanning sets of tight directions by n, yet their maxima agree at every cost below 2n and first differ at 2n. The results also include the rank obstruction for minimal temporary rules and a construction with fourteen rivals.

## What the observations force

Take a nonempty measurement panel. A feasible point obeys every observed upper bound. The observed face at a word consists of all feasible points attaining that bound. For realizable data a point a belongs to every matching nonempty catalogue exactly when some observed face is the singleton {a}. The formal test asks whether some face is contained in {a}. If a face is empty, no catalogue matches the data. Every a then passes both sides of the equivalence vacuously.

For the two lists in the sharpness example, every row wins strictly on at least one word by budget n. Its tight directions, which may include ties, span four dimensions by that budget. One separating word of minimum cost is (1,1,0,2n−2), with maxima 2 and 0 respectively.

The fourteen-rival construction has positive witnesses. Its uniqueness and no-ties guarantees apply to **every signed integer vector** whose coordinate sum is positive and at most T, where T = 30+11a+7b+3c for nonnegative integers a,b,c. Individual coordinates can be negative and arbitrarily large in magnitude. This includes ordinary nonnegative count vectors of positive cost through T.

## Compared targets

- Replication.antiExchange_iff_leastBases — Least generators characterize anti-exchange.
- Replication.independent_iff_antiExchange — Finite anti-exchange with empty closure of the empty set is equivalent to realization by independent score composition.
- Graviterra.Panels.forced_iff — For realizable data on a nonempty panel, a point is forced exactly when an observed face consists of that point alone. An empty face makes the formal criterion vacuous.
- Graviterra.Panels.positive_certificate — A strictly positive combination certifies a point under separation.
- Graviterra.Panels.doubled — An exposing word paired with separating tests decodes the list at the stated capacity.
- Graviterra.Panels.rank_budget — Minimal blockers obey the parity and first-win dimension bounds.
- Graviterra.Panels.fourteen_rivals — Fourteen essential rivals have no ties on signed integer vectors with coordinate sum in (0,T].
- Graviterra.Capacity.capacity — In at least two dimensions, k strictly exposed rows admit a determining panel of k times d positive integral words.
- Graviterra.Capacity.no_ties_lower — Any determining panel with unique winners has at least k times d entries.
- Graviterra.Capacity.spare_iff — With at least one spare slot, the panel must determine the full system of word inequalities and see the indicated coordinate subsets at strict wins. Both conditions together suffice.
- Graviterra.Capacity.spare_root_two — For the two profiles (1,0) and (0,√2), every finite panel permits a third profile that increases a future maximum.
- Graviterra.Capacity.tangent — A determining panel admits no nonzero inward movement preserving all strict maxima.
- Graviterra.Capacity.needed — The tight directions must separate profiles, and each row must have a strict win.
- Graviterra.Double.cutoff — The two signed lists agree below twice the budget and disagree at twice the budget.
- Graviterra.Double.common — The four common profiles each win with full tight rank.
- Graviterra.Double.extra — Each additional profile wins strictly and has full tight rank by the budget.
- Graviterra.Double.sign_winner — The common strict winner is unique for both lists under the given sign conditions.

## Scope

The constructive panel proof uses integral perturbations and ordered slopes. The comparisons cover the listed results. The formulas for tied winners, the geometric translation into facet normals, several asymptotic and extremal arguments need additional verification. The sharp error formula and certificate example have a companion comparison.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

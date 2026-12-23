# Independent composition, decoding panels and first wins

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-composition) · [Registration scope](../README.md#palomar-preflight-and-intake)

For finite score tables, the closure under repeated independent tests recovers least generators. This package also treats finite determination by specified integral measurements and the rank obstruction for minimal temporary rules.

## Compared targets

- Replication.antiExchange_iff_leastBases — Least generators characterize anti-exchange.
- Replication.independent_iff_antiExchange — Finite anti-exchange with empty closure of the empty set is equivalent to realization by independent score composition.
- Graviterra.Panels.forced_iff — A feasible panel forces a point exactly when some active face is a singleton.
- Graviterra.Panels.positive_certificate — A strictly positive combination certifies a point under separation.
- Graviterra.Panels.doubled — An exposing word paired with separating tests decodes the list at the stated capacity.
- Graviterra.Panels.rank_budget — Minimal blockers obey the parity and first-win dimension bounds.
- Graviterra.Panels.fourteen_rivals — A four-coordinate construction yields fourteen essential rivals without ties.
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

# The sharp first-win tradeoff and the parity ceiling

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-ceiling) · [Registration scope](../README.md#palomar-preflight-and-intake)

At cost N+1 the sharp number of essential rivals is 2ᵈ−1−r when the first winning counts have rank at least r. The upper bound uses real gains. The matching construction gives nonnegative integer profiles, exactly r independent first winners, a unique nontrivial rule at N and the identity closure thereafter. The proof treats d ≥ 4 and N ≥ 9d+20.

## Compared targets

- Graviterra.Extension.one_more — Raise the rank by one while adding a coordinate and exactly 2ⁿ−1 contacts.
- Graviterra.Extension.raise_many — Iterate the rank extension with a reserve for each step.
- Graviterra.Extension.four_starts — Reduce all ranks to four families of starting configurations.
- Graviterra.Extension.realize — Convert a signed configuration into nonnegative integer scores with strict priorities and anti-exchange at all budgets.
- Graviterra.Extension.all_ranks — Combine extension and realization under the four seed hypotheses.
- Graviterra.Extension.seed_four — Construct the four-dimensional rank-one family with reserve.
- Graviterra.Extension.fourteen_offsets — Realize fourteen contacts for all prescribed offsets starting at cost 30.
- Graviterra.Extension.seed_two — Give the thirteen-contact rank-two family with reserve.
- Graviterra.Extension.rank_two — Construct a three-dimensional five-contact configuration with two first wins.
- Graviterra.Extension.rank_three — Construct a three-dimensional four-contact configuration with three first wins.
- Graviterra.Ceiling.dyadic — Derive the dyadic expansion from parity descent and the hull condition.
- Graviterra.Ceiling.configurations — Fill every parity class and expose every contact in all dimensions at least five.
- Graviterra.Ceiling.maximal_offsets — Realize the full three-parameter family of costs in every dimension at least five.
- Graviterra.Ceiling.eventual — Realize 2ᵈ−2 rivals at every T ≥ 9d+21 for d ≥ 4.
- Graviterra.Ceiling.ceiling_upper — Bound arbitrary minimal real gain systems given a lower bound on first-win rank.
- Graviterra.Ceiling.sharp_rank — Prove both attainment and optimality for every 1 ≤ r ≤ d, d ≥ 4 and N ≥ 9d+20. All seeds are constructed internally.

## Scope

The construction works in a signed integer lattice before passage to counts. The cube hull is expressed through integral support inequalities. This comparison does not include the classification for d = 2 or 3, the general converse in Section 23, or the separate numerical illustration of Section 26. The conditional induction lemma and its five earlier comparisons are subsumed here by the complete rank result.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

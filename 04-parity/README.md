# The geometric criterion for parity extremizers

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-parity) · [Registration scope](../README.md#palomar-preflight-and-intake)

When the number of essential rivals is two below the number of parities, a minimal system exists exactly when there is an empty count polytope with the required contacts, ray separation and parity coverage. The equivalence also holds with a deadline on the first strict win.

## Compared targets

- Graviterra.Criterion.noEarlier — Exclude every strictly earlier positive-cost win for a candidate configuration.
- Graviterra.Criterion.reverse — Recover a minimal system of gains and its winning count from the configuration.
- Graviterra.Criterion.hull_iff — Identify the supporting-inequality definition of the hull with the real convex hull.
- Graviterra.Criterion.primal_iff — Prove that the exposed-ray and supporting-form criteria are equivalent.
- Graviterra.Criterion.forward — Choose least-cost contacts, cover all parities and bound the first winning cost by twice the old budget.
- Graviterra.Criterion.characterization — Characterize attainment of the parity bound without a prescribed deadline.
- Graviterra.Criterion.deadline — Characterize attainment together with a strict win by any prescribed deadline.
- Graviterra.Criterion.next_cost — Specialize the geometric characterization to a win at the next budget.
- Graviterra.Frontier.premise_iff — Identify the word and gain formulations of minimality.
- Graviterra.Frontier.strict_exit — Strengthen weak ties at private witnesses without losing the next win.
- Graviterra.Frontier.upper_limit — Prove J ≤ H ≤ 2ᵈ−2 for every d ≥ 2.
- Graviterra.Frontier.H_iff — Characterize equality for H as an equality of actual suprema.
- Graviterra.Frontier.J_iff — Characterize equality for J including the private strict win requirement.
- Graviterra.Frontier.every_rank_one — Compute J and H for d ≥ 4 and N ≥ 9d+20.
- Graviterra.Frontier.all_offsets — Prove both equalities on all specified offsets starting in dimension five.
- Graviterra.Frontier.all_four — Prove both equalities in dimension four at all specified offsets.
- Graviterra.Frontier.three_lower — Derive the three-probe lower bound five for all budgets at least three.
- Graviterra.Frontier.two — Compute the exact two-probe answer at every positive budget.

## Scope

Counts are natural vectors. The convex hull is in a real coordinate space. Extremality of a nonzero ray is tested after normalization by total count. All parities must occur and the cardinality condition makes the coverage exact. Minimality is stated for real gains and the old budget. The geometric criterion uses at least two rivals. The three-probe upper bound and the general transport argument are outside this comparison. The direct proof yields stabilization and the stated value in dimensions two and at least four.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

# Three independent wins and strict integer priorities at every prefix

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Scores add over nonnegative integer counts on finitely many probes. Word cost is the sum of the counts. For finitely many labels, nonnegative integer scores can be refined to separate all labels on every nonempty word through a prescribed finite budget while preserving strict comparisons there. A label lies in the closure of a set when, on each such word, some member scores at least as much as that label. Separation implies anti-exchange for this closure.

Suppose a finite family of real score rows blocks every strict root win at costs 1 through N, deleting any rival restores a strict win in that range, and the root wins strictly at cost N+1. New nonnegative integer scores separate labels on nonempty words through N+1. Some rival strictly beats the root on each nonempty word through N. For each rival there is such a word where it strictly beats the root and the root strictly beats all other rivals. Every original strict root win at N+1 persists. Closure satisfies anti-exchange at every budget and equals the identity from N+1 onward.

Separately, the three marked count vectors in the six-probe table with 59 rivals and budget ten are linearly independent over the reals.

## What happens to ties

The refinement theorem starts from nonnegative integer scores and preserves all strict comparisons within its chosen horizon. The construction from real scores has different guarantees. It supplies a strict blocker for each affordable word, with no requirement that the blocker keep its previous identity. It combines the integer approximation in [04-natural](../04-natural/README.md) with a priority for each label. Anti-exchange means that two distinct labels outside a set’s closure cannot each enter the closure when the other is added.

The independent vectors in the 59-rival example are (2,2,2,2,3,0), (2,2,2,3,2,0) and (6,1,1,1,1,1). Their first-win comparisons are checked separately in [04-tables](../04-tables/README.md).

## Compared targets

- Graviterra.Scores.refine_order — Preserve all strict comparisons of natural scores through a finite horizon while separating every label pair.
- Graviterra.Scores.strict_anti — Derive anti-exchange from pairwise separation on every measured word.
- Graviterra.Scores.all_prefixes — From a minimal real premise and a win at the next length, construct natural scores with strict private wins, a strict blocker for each affordable word, anti-exchange at every prefix and identity closure from the exit onward.
- Graviterra.Tables.three_marks — The three marked words in the 59-rival table are linearly independent over the reals.

## Scope

The real premise must have a strict root win at cost N+1. The new table preserves every such win and supplies at least one strict blocker per affordable word. It need not preserve the identity of every earlier blocker. Score separation holds through N+1. At larger budgets the conclusion concerns closure. The independence calculation uses the budget-ten table from 04-tables.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

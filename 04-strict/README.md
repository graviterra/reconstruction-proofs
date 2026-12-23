# Three independent wins and strict integer priorities at every prefix

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Local Palomar candidate for [One more copy. How independent tests reveal hidden generators](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf). Publication is on hold.

The proof of the general construction combines the integer approximation in 04-natural with a priority for each label. A direct linear-independence calculation supplements the first-win checks in 04-tables.

## Compared targets

- Graviterra.Scores.refine_order — Preserve all strict comparisons of natural scores through a finite horizon while separating every label pair.
- Graviterra.Scores.strict_anti — Derive anti-exchange from pairwise separation on every measured word.
- Graviterra.Scores.all_prefixes — From a minimal real premise and a win at the next length, construct natural scores with strict private wins, all old blockers, anti-exchange at every prefix and identity closure from the exit onward.
- Graviterra.Tables.three_marks — The three marked words in the 59-rival table are linearly independent over the reals.

## Scope

The gain hypothesis is Premise with a winning word of cost N+1. The new scores preserve all such root wins. All label scores are distinct on positive words up to this cost. At later lengths the conclusion concerns the closure. The table appears with exactly the data from 04-tables.

## Verification

The standalone Challenge.lean specifies the statements using intentional placeholders. Solution.lean imports the completed proofs and does not import the challenge. The local Comparator accepted the named targets with Lean, NanoDa and con-ron. See verification/report.json and verification/README.md. Verify this directory with sha256sum -c SHA256SUMS.

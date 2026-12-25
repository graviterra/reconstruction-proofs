# Integer certificates for first-winning words

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Nineteen explicit tables of nonnegative integer scores cover four probes at budgets 1 through 11 and 29, and seven six-probe examples at budgets 4, 6, 10, 65 and 74. A permitted word has nonnegative integer counts with positive sum and satisfies the table mask. Four-probe tables require the last two counts to vanish. The cost is the sum of counts and the score is a dot product.

For each table of budget N the proof checks the budget, rival count, number of marked words and largest score entry. Each rival has a specified permitted word of cost at most N where it strictly beats the root and the root strictly beats all other rivals. The marked words have cost N+1 and are exactly the strict root wins among permitted words through that cost. Their recorded root and best rival scores are exact. On every other permitted word through N+1 some rival strictly beats the root.

## How the certificates work

The [table definitions and integer certificates](TetraStereo/Examples.lean) supply all the data. Four-probe rows have two trailing zeros and the word mask forces those last coordinates to vanish. Every pair consists of one rival and its own deletion witness. Each mark gives the winning word, the root total and the best rival total.

The [checker](TetraStereo/Tables.lean) assumes that all rival totals are at most the root total, then splits a count at an integer threshold. In a rejected branch a nonnegative integer sum of valid inequalities forces a strictly larger constant on the left and no smaller coefficient in any coordinate. In a surviving branch the lower bounds use the entire budget and specify a listed word. The proof verifies all listed scores and private comparisons separately.

[Table sources, hashes and numerical results](PROVENANCE.md) include all nine archived JSON files and ten additional tables for the four-probe lower bounds.

## Verified statements

- [Graviterra.Tables.fourteen_verified](TetraStereo/Examples.lean#L112)
- [Graviterra.Tables.thirteen_verified](TetraStereo/Examples.lean#L197)
- [Graviterra.Tables.fiftyEight_verified](TetraStereo/Examples.lean#L467)
- [Graviterra.Tables.fiftyNine_verified](TetraStereo/Examples.lean#L740)
- [Graviterra.Tables.sixtyTwo_verified](TetraStereo/Examples.lean#L1106)
- [Graviterra.Tables.rankFour_verified](TetraStereo/Examples.lean#L1504)
- [Graviterra.Tables.fiftyThree_verified](TetraStereo/Examples.lean#L1765)
- [Graviterra.Tables.earlier_verified](TetraStereo/Examples.lean#L1976)
- [Graviterra.Tables.fortyThree_verified](TetraStereo/Examples.lean#L2223)
- [Graviterra.Tables.budget1_verified](TetraStereo/Examples.lean#L2274)
- [Graviterra.Tables.budget2_verified](TetraStereo/Examples.lean#L2341)
- [Graviterra.Tables.budget3_verified](TetraStereo/Examples.lean#L2427)
- [Graviterra.Tables.budget4_verified](TetraStereo/Examples.lean#L2502)
- [Graviterra.Tables.budget5_verified](TetraStereo/Examples.lean#L2586)
- [Graviterra.Tables.budget6_verified](TetraStereo/Examples.lean#L2664)
- [Graviterra.Tables.budget8_verified](TetraStereo/Examples.lean#L2746)
- [Graviterra.Tables.budget9_verified](TetraStereo/Examples.lean#L2825)
- [Graviterra.Tables.budget10_verified](TetraStereo/Examples.lean#L2898)
- [Graviterra.Tables.budget11_verified](TetraStereo/Examples.lean#L2977)

The kernel checks integer certificates that rule out whole regions of the count grid. The auxiliary generators and optimizers are outside the trusted proof. The statements concern the supplied tables. Upper bounds over all tables, rank calculations and asymptotic claims belong to separate arguments.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

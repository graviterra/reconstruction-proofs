# Integer certificates for first-winning words

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[One more copy. How independent tests reveal hidden generators](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Sections 19, 20 and 26, concrete score tables and every constructive lower bound in the four-probe budget table

Nineteen score tables are certified using integer arithmetic. The proofs establish each private deletion witness, all first-winning words, their root and best-rival scores, the maximum table entry and strict blockers at every other nonempty word through the first-winning budget.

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

This is a local preparation for Palomar. The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification. No registration or publication is asserted.

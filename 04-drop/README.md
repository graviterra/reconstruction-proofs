# The first drop and recovery with four probes

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[One more copy. How independent tests reveal hidden generators](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Section 20, the first four-probe drop and recovery and all lower bounds in the table

For four probes the largest minimal premise drops from twelve at budget three to eleven at budget four, then returns to twelve at budget five. The same three exact values hold when a win at the next budget is required. Integer score tables supply all the lower bounds through budget eleven.

The upper bound splits the contacts into the two possible parities of total cost. At budget three the contacts of even cost contribute at most four. At budget four the contacts of odd cost contribute at most four. A kernel-checked search excludes a fifth in each case. A collision of the remaining parities would give an integral midpoint, so the other contacts contribute at most eight and seven respectively.

The recovery at five uses a second checker in [Search.lean](TetraStereo/Search.lean). It allows any two parity patterns to be absent. For every remaining possibility it tests an explicit integer obstruction involving at most four contacts. The tree in [Check5.lean](TetraStereo/Check5.lean) uses the pair, triple and quadruple obstructions from the four-probe supplement. The kernel verifies every combination and every branch.

The lower bounds use the [same explicit tables](TetraStereo/Examples.lean) as the integer certificates package. The [bridge to the extrema](TetraStereo/Bounds.lean) turns the score comparisons into real additive gain rows. Examples.lean also contains auxiliary six-probe tables, which do not enter the statements here.


## Verified statements

- [Graviterra.Four.four_upper](TetraStereo/Dip.lean#L201)
- [Graviterra.Four.witnessed](TetraStereo/Bounds.lean#L89)
- [Graviterra.Four.first_drop](TetraStereo/Bounds.lean#L105)
- [Graviterra.Four.at5](TetraStereo/Check5.lean#L157)
- [Graviterra.Four.recovery](TetraStereo/Extended.lean#L9)

The proof checks small positive integer combinations and counts the remaining parity classes by projection or a complete decision tree. It does not assert the numerical upper bounds beyond the fifth budget.

This is a local preparation for Palomar. The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification. No registration or publication is asserted.

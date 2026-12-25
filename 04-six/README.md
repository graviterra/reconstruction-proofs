# The exact four-probe maximum at six copies

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

With four probes and budget six, the largest minimal premise has twelve rivals. Both extrema satisfy J(4,6) = H(4,6) = 12.

A word records nonnegative integer counts of the probes. Its cost is their sum. Each label scores the dot product of its real row with the counts. For H, some rival must tie or beat the root on every word of cost one through six, and deleting any one rival must give the root a strict win on such a word. For J, each rival must strictly beat the root on a word in this range where the root strictly beats every other rival. The root must also strictly beat all rivals on some word of cost seven. The same maximum holds with these extra requirements.

The Lean definition of J requires a private strict win on the deletion witness itself. Section 10 allows a separate outright win. The small gain shift in Section 12 preserves attainable sizes while making each deletion witness strict.

## The upper and lower bounds

At most 2 of the fifteen nonzero parity patterns may be absent in a counterexample. The [symmetry argument](TetraStereo/Orbits.lean) covers every ordering of the four coordinates and reduces the possibilities to 13 cases. The [checker](TetraStereo/Search.lean) visits a required parity class and tests every count vector of that parity.

The [integer certificates](TetraStereo/Class6.lean) contain 6,244 parity queries and 75,629 eliminations. Each hexadecimal number stores 60 bits per possible count vector, in lexicographic order. The low twelve bits in a field select three earlier contacts by four-bit indices. Four twelve-bit coefficients specify a nonnegative integer combination of this vector with the selected contacts. A rejection is valid only when the combination uses two distinct contacts with positive weights and reduces to a nonempty affordable word. Every other candidate must continue to a checked branch.

The lower bounds use the [same explicit tables](TetraStereo/Examples.lean) as the integer certificates package. The [bridge to the extrema](TetraStereo/Bounds.lean) turns the score comparisons into real additive gain rows. Examples.lean also contains auxiliary six-probe tables, which do not enter the statements here.

## Verified statements

- [Graviterra.Four.at_six](TetraStereo/Six.lean#L10)

This comparison covers the stated budget. The individual decision trees replace the original external search by a direct kernel proof. It makes no assertion about larger budgets.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

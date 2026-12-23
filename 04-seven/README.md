# The exact four-probe maximum at seven copies

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-seven) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Section 20, four probes and seven copies

At seven copies, the largest minimal premise for four probes has exactly 13 rivals. This value is still attained if a win must occur at the very next copy.

At most 1 of the fifteen nonzero parity patterns may be absent in a counterexample. The [symmetry argument](TetraStereo/Orbits.lean) covers every ordering of the four coordinates and reduces the possibilities to 4 cases. The [checker](TetraStereo/Search.lean) visits a required parity class and tests every count vector of that parity.

The [integer certificates](TetraStereo/Class7.lean) contain 7,396 parity queries and 107,178 eliminations. Each hexadecimal number stores 60 bits per possible count vector, in lexicographic order. The low twelve bits in a field select three earlier contacts by four-bit indices. Four twelve-bit coefficients specify a nonnegative integer combination of this vector with the selected contacts. A rejection is valid only when the combination uses two distinct contacts with positive weights and reduces to a nonempty affordable word. Every other candidate must continue to a checked branch.

The lower bounds use the [same explicit tables](TetraStereo/Examples.lean) as the integer certificates package. The [bridge to the extrema](TetraStereo/Bounds.lean) turns the score comparisons into real additive gain rows. Examples.lean also contains auxiliary six-probe tables, which do not enter the statements here.


## Verified statements

- [Graviterra.Four.at_seven](TetraStereo/Seven.lean#L10)

This comparison covers the stated budget. The individual decision trees replace the original external search by a direct kernel proof. It makes no assertion about larger budgets.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

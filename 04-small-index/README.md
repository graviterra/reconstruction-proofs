# Graviterra · Small-index superlattices of the empty unit simplex

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-small-index) · [Registration scope](../README.md#palomar-preflight-and-intake)

Let P be the representatives of the four-dimensional superlattice modulo integers in the half-open unit cube. If every nonzero such representative has coordinate sum greater than one, and p is the cardinality of P with p at most six, the quotient group is cyclic.

The key case is p = 4. In a group of exponent two every residue has half-integral coordinates. Two distinct nonzero residues and their nonzero sum would have total height at least 9/2. But their contribution in any coordinate is at most one. This rules out the only possible noncyclic case.

The conclusion produces digits a with entries between 0 and p−1. The rows obtained by reducing the first p multiples modulo p and dividing by p give exactly P. The sum of least residues in every nonzero row is strictly greater than p. This supplies the algebraic reduction before normalizing generators by units and permutations.

[Statements](Challenge.lean) · [Proofs](TetraStereo/Cyclic.lean) · [Verification](verification/README.md)

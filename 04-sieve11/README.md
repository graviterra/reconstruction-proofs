# Graviterra · Anchor cell reduction for simple four-dimensional tops, part 12 of 12

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 23 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-sieve11) · [Registration scope](../README.md#palomar-preflight-and-intake)

This part checks 93,490 scaled tops in 11 residue layers. Only 13 require the final two-parity argument. Under the integer price restriction and the lattice-point inequality on the half-open anchor parallelepiped, every surviving top belongs to the explicit residual list. The checked root numbers, starting at zero, are 23, 37, 47, 63, 89, 102, 110, 114, 125, 132, 138.

Write Q for the scaled top, p for the index, M for the sum of Q minus p and a for the residue generator. The coordinate sum of a must be divisible by p if the unit cost is the only possibility. Otherwise an extra unit of cost forces the sum of Q plus its smallest coordinate to be at most 30p.

For a lattice point y the four values Wᵢ = |y|Qᵢ − Myᵢ are scaled anchor coordinates. Every nonzero point in the cell 0 ≤ Wᵢ < pM must dominate Q. A point on a single ray violates primitivity. A mixed point must dominate Q by descent. These two necessary tests define Possible.

The [arithmetic](TetraStereo/Sieve.lean) reads certificates in blocks of 40 base-10¹² digits. Zero requires residual membership. One checks the price obstruction. Every other digit proposes an obstructing lattice point. The solver checks the residue, four inequalities, positive sum and failure to dominate Q. The kernel checks each alternative.

[Statement](Challenge.lean) · [Proof](TetraStereo/All11.lean) · [Metadata](formalization.yaml) · [Comparison](verification/report.json)

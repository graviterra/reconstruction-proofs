# Graviterra · The simple-top alternative

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-conclusion) · [Registration scope](../README.md#palomar-preflight-and-intake)

Take a four-dimensional geometric configuration with fourteen contacts and last blocked budget \(N\le29\). Suppose the displacements from the four neighboring vertices to the top form the columns of a nonsingular integral matrix \(A\). Write \(p=|\det A|\). Then

* either \(p=1\), \(N=29\), the top costs 30, and a total-preserving lattice isomorphism sends the configuration to one of three ordered tables with top \((3,7,9,11)\),
* or \(7\le p\le1806\).

The second branch gives necessary conditions. It supplies no example. The theorem concerns simple tops. The question for arbitrary tops remains open.

## Reading the Lean proof

[Challenge](Challenge.lean) states the result in the original nonnegative count coordinates. It defines the incident columns by exposure, and includes every row of the three tables. [Conclusion](TetraStereo/Conclusion.lean) proves the alternative. No result of an external search is an input.

1. [NoOrigin](TetraStereo/NoOrigin.lean) rules out the origin as the other endpoint of an incident edge. [Incident](TetraStereo/Incident.lean) establishes the supporting orthant. [Adapter](TetraStereo/Adapter.lean) transports the configuration to edge coordinates.
2. [Geometric](TetraStereo/Geometric.lean) uses the [index cap](TetraStereo/Normalize.lean) and rules out indices two through six. [Pivot](TetraStereo/Pivot.lean) and [Transfer](TetraStereo/Transfer.lean) turn the geometry into the input of [Joined](TetraStereo/Joined.lean), including the parity digits.
3. [UnitBasis](TetraStereo/UnitBasis.lean) supplies a lattice basis in the remaining index-one case. [Original](TetraStereo/Original.lean) invokes the smooth classification, including the cost-preserving change of coordinates.

[Three targets](formalization.yaml) · [Solution](Solution.lean) · [Comparator](verification/report.json) · [Independent replay](verification/checker.log)

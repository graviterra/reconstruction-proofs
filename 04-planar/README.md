# Planar forcing and determination extrema

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 22 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/04-planar) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Statements](Challenge.lean) · [Planar proofs](TetraStereo/Planar.lean) · [Verification](verification/README.md)

There are k ≥ 1 indispensable real profiles on two probes. A measurement is a pair of nonnegative counts. Its value is the largest scalar product with a profile. The theorem **Graviterra.Ties.planar_minima** proves the two sharp minima in Section 7 over all such families.

| Recovery requirement | Least number of measurements |
| --- | --- |
| Every matching finite list must contain all k numerical profiles | 2k + 1 |
| Every matching list of at most k profiles must equal the original up to reindexing | 2k |

The [vertex reduction](TetraStereo/Vertices.lean) handles both problems once a sharp price is known for making k points vertices of measured halfspaces. The planar proof of that price uses only ordered directions and a family of explicit examples. It requires no higher-dimensional polytope bound.

## Why k vertices cost at least k+1 measurements

Normalize a nonzero row (r,s) by the parameter t = r/(r+s). A profile (x,y) then has normalized score y + t(x−y). Assign to every vertex its largest active t. The active rows at a vertex have rank two, so each vertex has at least two different active directions. No assigned t can be the smallest measured direction.

Suppose two vertices receive the same maximizing row. Their normalized scores coincide there. To the left, the profile with larger slope has smaller or equal score. At every row active for this profile the other profile must therefore attain equality as well. Rank two forces the vertices to coincide. Thus each distinct vertex receives a distinct row, and at least one measured row is left over. The formal proof also handles a zero row by giving it parameter zero.

## Attaining the count

Measure (j,1) for j from 0 to k, at height j². Consecutive lines i and i+1 meet at

$$
(2i+1,-i(i+1)).
$$

The slack in row j is (j−i)(j−i−1), which is nonnegative for integral j. These k distinct intersections are feasible vertices. The proof verifies this by showing that both active equalities must hold at each endpoint of any feasible open segment containing the intersection.

The [three comparison targets](verification/targets.txt) cover the vertex lower bound, its construction and the two minima together. The three statements include both arbitrary finite index types and arbitrary two-element probe types as appropriate.

The authors used AI assistance in developing and checking the proofs. Verification records local kernel checks.

# Planar forcing and determination extrema

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Independent statements](Challenge.lean)

**How many measurements does it take to recover a list on two probes?** A real profile $(x,y)$ scores $rx+sy$ on the count pair $(r,s)$. A measurement reports the largest score in the list. Consider $k\ge 1$ profiles, each of which wins strictly somewhere. A panel is a finite set of nonnegative integer count pairs, possibly including zero.

[Graviterra.Ties.planar_minima](TetraStereo/Planar.lean) gives both minima in Section 7 over all such families and panels. A list matches when it gives the same maximum on every measured pair.

| Recovery requirement | Least number of measurements |
| --- | --- |
| Every matching finite list contains all $k$ numerical profiles | $2k+1$ |
| Every matching list of at most $k$ profiles equals the original up to reindexing | $2k$ |

Both counts are attained. The first requirement allows a competitor to include additional profiles. The second uses the limit on list size to recover the entire list.

## Why k vertices cost at least k+1 measurements

Take an arbitrary real height $G(w)$ for each measured pair $w$ in a finite set $Q$. Suppose $k\ge 1$ distinct points are vertices of the intersection of the halfspaces $w\cdot x\le G(w)$. **Graviterra.Ties.planar_bound** gives $|Q|\ge k+1$. The proof first tightens the heights to the measured maxima of the selected points. Each chosen vertex remains a vertex.

Normalize a nonzero row $(r,s)$ by $t=r/(r+s)$. Its normalized score at $(x,y)$ is $y+t(x-y)$. Assign each vertex a row with largest active $t$. At a vertex, the rows on which equality holds have rank two. This gives at least two distinct active directions, so the smallest measured direction is never assigned. Lean gives a zero row parameter zero.

If two vertices receive the same row, their normalized scores coincide there. At every smaller parameter the profile with larger slope has score at most that of the other profile. Every row active for the larger-slope profile must therefore be active for both. Rank two forces the two vertices to coincide. Thus distinct vertices receive distinct rows and at least one row remains unused.

## Attaining the count

**Graviterra.Ties.planar_examples** uses rows $(j,1)$ at heights $j^2$ for $0\le j\le k$. Consecutive lines $i$ and $i+1$ meet at
$$
(2i+1,-i(i+1)).
$$
The slack in row $j$ is $(j-i)(j-i-1)$, nonnegative for integral $j$. Each intersection lies on two independent active lines, giving $k$ distinct feasible vertices. The construction also allows an empty index type. The minima require a nonempty family.

## Sources and verification

The [vertex reduction](TetraStereo/Vertices.lean) shared with [04-vertices](../04-vertices/README.md) converts the sharp geometric count to the two minima. This direct proof of the planar case uses no higher-dimensional upper bound theorem. The separate [04-positive](../04-positive/README.md) project explains how to omit zero when lengths are unrestricted.

Michael J Reale directed the Graviterra research. ChatGPT Astra contributed to the mathematics, formalization and writing. Codex assisted with the Lean port, checking and exposition. The [metadata](formalization.yaml) records the contributors and related work.

[Solution.lean](Solution.lean) imports the proofs separately from the statement placeholders in [Challenge.lean](Challenge.lean). The [saved Comparator report](verification/report.json) records acceptance by Lean, NanoDa and con-ron. The [separate replay](verification/README.md) retained dependency caches.

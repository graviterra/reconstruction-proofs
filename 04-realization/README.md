# Constructing efficient measurement panels in dimensions at least two

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Independent statements](Challenge.lean)

**For every $d\ge2$ and $k\ge1$, one family of $k$ profiles admits small panels for two different recovery problems.** Each profile is a vector in $\mathbb R^d$ that wins strictly on some word. A word is a nonnegative integer count vector, possibly zero. A panel reports the largest dot product with a profile at each of finitely many words.

## What the construction guarantees

Write $j=\lfloor d/2\rfloor$. Section 7 of *One more copy* uses the threshold $t=p_d(k)$. In Lean this is the least integer $p\ge d$ with $F(d,p)\ge k+1$, where
$$
F(d,p)=
\begin{cases}
\binom{p-j}{j}+\binom{p-j-1}{j-1} & d=2j,\\
2\binom{p-j-1}{j} & d=2j+1.
\end{cases}
$$
This convention gives $t=d$ for $k=1$.

[Graviterra.Ties.panels_exist](TetraStereo/Actual.lean) constructs both panels for the same family. They may use different words. A competitor matches if it gives the same maximum at every measured word.

| Requirement | Guaranteed panel size |
| --- | --- |
| Every matching finite list contains all $k$ numerical profiles | At most $k+t$ |
| Every matching list of at most $k$ profiles equals the original up to reindexing | At most $\min(kd,k+t)$ |

**Graviterra.Ties.cyclic_minima** proves that these are the two least achievable sizes over all such families **under a vertex bound**. For every finite set $Q$ of $p$ words and arbitrary real heights $G(w)$, take any finite selection of $v\ge2$ vertices of
$$
\{x\in\mathbb R^d: w\cdot x\le G(w)\text{ for all }w\in Q\}.
$$
The hypothesis is $v+1\le F(d,p)$. Section 7 derives the bound using McMullen’s upper bound theorem. Here the inequality is an explicit input to the minima theorem. The constructions in the table hold unconditionally.

## Building the vertices

1. **Choose the roots.** On the nodes $0,\ldots,p-1$, select a set $S$ of $d$ roots. At a missing node $a$, count the roots greater than $a$. In [Graviterra.Cyclic](TetraStereo/Roots.lean), **even_count** gives at least $\binom{p-\lceil d/2\rceil}{\lfloor d/2\rfloor}$ choices with every such count even when $d\le p$. For $2\le d<p$, **alternating_count** gives at least $F(d,p)$ choices with constant parity, even or odd. When $k+1\le F(d,p)$, **patterns** selects $k$ distinct choices excluding $\{0,\ldots,d-1\}$.
2. **Choose the signs.** For any root set with constant gap parity, [Graviterra.Sign.signs](TetraStereo/Sign.lean) chooses $s=\pm1$ so that $f(X)=s\prod_{a\in S}(X-a)$ is nonnegative on the specified nodes. **margin** gives $f(i)\ge1$ at each missing node in the range. **polynomial** establishes the product formula, degree $|S|$, leading coefficient $s$ and exact natural roots. **Graviterra.Ties.signed_selection** chooses the patterns and signs together.
3. **Use a common system of inequalities.** [Graviterra.Ties.moment_realization](TetraStereo/Moment.lean) takes distinct signed patterns as above for $2\le d\le p$. Normalize each polynomial by $2\sum_{i=0}^{d-1}f(i)-s$. At least one of these first nodes is missing, so the divisor is positive. The normalized polynomials yield distinct vertices using at most $p$ nonnegative integer rows with real heights.
4. **Pass to measurements.** [Graviterra.Ties.vertex_realization](TetraStereo/Actual.lean) uses $p=t$ for $k\ge2$ and handles one vertex directly with $d$ rows. Tightening each height to the largest dot product among the chosen vertices preserves those vertices. The [vertex reduction](TetraStereo/Vertices.lean) then gives the two panel bounds.

## Sources and verification

[04-cyclic](../04-cyclic/README.md) shares the threshold arithmetic and [04-vertices](../04-vertices/README.md) shares the reduction. The signed polynomial construction supplies the existence argument for the latter. The separate [04-planar](../04-planar/README.md) project proves both planar minima directly.

Michael J Reale directed the Graviterra research. ChatGPT Astra contributed to the mathematics, formalization and writing. Codex assisted with the Lean port, checking and exposition. The [metadata](formalization.yaml) records the contributors and related work.

[Solution.lean](Solution.lean) imports the proofs separately from the statement placeholders in [Challenge.lean](Challenge.lean). The [saved Comparator report](verification/report.json) records acceptance by Lean, NanoDa and con-ron. The [separate replay](verification/README.md) retained dependency caches.

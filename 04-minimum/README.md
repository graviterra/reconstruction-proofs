# Sharp spare-capacity minima with nonnegative integer profiles

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Statements](Challenge.lean) · [Main proofs](TetraStereo/Gap.lean) · [Verification](verification/README.md)

**How few measurements can determine all future maxima?** Among irredundant families of 100 profiles in four dimensions, the sharp minimum is **116** for every competitor cap $m>100$. A family of nonnegative integer profiles attains this minimum, even against competitors with real coordinates.

## What a panel determines

A word $w$ is a vector of $d$ nonnegative integer counts. A set $A$ of $k$ real profiles in $d$ dimensions gives the response

$$
H(w)=\max_{a\in A}\langle a,w\rangle
$$

on every word. We require each profile to win strictly at some word with every coordinate positive. This is the irredundancy hypothesis in the formal statements.

A panel $E$ is a finite set of words. It **determines** $H$ at capacity $m$ if every candidate set of at most $m$ real profiles matching $H$ on $E$ also matches $H$ on every word. The candidate can differ from $A$. Matching requires that each candidate score be at most the reported value and that at least one candidate attain it. The cost is the number of distinct measured words, regardless of their lengths.

## The sharp minimum

Fix $d\ge 2$ and $1\le k<m$. Minimize $|E|$ over all pairs consisting of an irredundant real family $A$ of size $k$ and a panel determining its response. The theorem `spare_minimum` gives

$$
\boxed{k+p_d(k)}, \qquad
p_d(k)=\min\{p\in\mathbb N\mid p\ge d,\ F_d(p)\ge k+1\}.
$$

Writing $d=2j$ or $d=2j+1$, the [binomial formulas](TetraStereo/Cyclic.lean) are

$$
F_{2j}(p)=\binom{p-j}{j}+\binom{p-j-1}{j-1},
\qquad
F_{2j+1}(p)=2\binom{p-j-1}{j}.
$$

For $p\ge d+1$ these are cyclic polytope facet counts. The convention $F_d(d)=2$ includes the single-profile case $p_d(1)=d$. For the opening example, [`Graviterra.Cyclic.hundred`](../04-cyclic/Challenge.lean) computes $F_4(15)=90$ and $F_4(16)=104$. The threshold for at least 101 facets of the cyclic polytope is 16, so the minimum is $100+16$.

The theorem `integer_minimum` supplies a family with nonnegative integer coordinates whose downward convex hull has exactly $p_d(k)$ facets and whose smallest determining panel has exactly $k+p_d(k)$ words. The minimum over families is independent of the spare capacity $m-k$. For a specified family, the [facet criterion](../04-facets/README.md) decides existence and gives the minimum when finite.

## Why the threshold is attained

A **complete** panel gives enough inequalities $\langle x,w\rangle\le H(w)$ to imply all such inequalities for an arbitrary real vector $x$. From a determining panel one can remove at least $k$ words and retain a complete panel. The [facet bounds](TetraStereo/Spectrum.lean) force at least $p_d(k)$ words to remain. Conversely one can extend a complete panel to a determining panel by adding one strictly winning, everywhere positive word per profile.

For $k\le d$ the construction starts with $k$ negative coordinate vectors. For $k>d$ a discrete sweep of integer rows finds more feasible patterns than needed and locates enough surplus patterns within one set of $d+1$ rows. An affine slice removes exactly the excess. The surviving vertices give a rational family with a complete panel of at most $p_d(k)$ words. A common dilation and translation give nonnegative integer profiles while preserving completeness for the transformed response.

## Compared targets

The [15 selected declarations](verification/targets.txt) follow the construction.

- [`sweep`](TetraStereo/Sweep.lean), [`transform`](TetraStereo/Transform.lean) and [`slopes`](TetraStereo/Slope.lean) locate the excess, normalize the chosen rows and choose integral slopes.
- [`count_slice`](TetraStereo/CountSlice.lean) counts vertices. [`region_words`](TetraStereo/Row.lean) combines repeated inequalities for the same word.
- [`improve` and `attainment`](TetraStereo/Attainment.lean) pass from a system including all coordinate bounds to the response of its vertices. [`trim`](TetraStereo/Trim.lean) produces exactly $k$ rational profiles.
- [`transfer`](TetraStereo/Transfer.lean), [`whole_basis` and `transfer_whole`](TetraStereo/IntegralAttainment.lean) handle coordinate bijections and nonnegative integer realization.
- [`fill_gaps`, `spare_minimum`, `integer_panel` and `integer_minimum`](TetraStereo/Gap.lean) establish the minimum and its attainment. The comparison concerns the lower endpoint of the range of facet counts.

## Verification

[Challenge.lean](Challenge.lean) specifies the statements with intentional placeholders. [Solution.lean](Solution.lean) imports the proofs independently. The [Comparator report](verification/report.json) records the results for Lean, NanoDa and con-ron. The [replay log](verification/checker.log) covers the local proof modules and Solution. Run `sha256sum -c SHA256SUMS` in this directory to check the files.

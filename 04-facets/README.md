# One spare profile, the downward hull and the exact facet cost

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Statements](Challenge.lean) · [Main proofs](TetraStereo/Radial.lean) · [Verification](verification/README.md)

**When do finitely many maxima determine all future maxima?** With room for even one extra competing profile, the answer depends on which facets the available measurements can expose. When finite determination is possible in dimension at least two, the least number of measurements is the number of facets plus the number of irredundant profiles.

## What a panel determines

Let $A$ be a nonempty set of $k$ real profiles in $d$ dimensions. For every word $w$, a vector of $d$ nonnegative integer counts, $A$ realizes the response

$$
H(w)=\max_{a\in A}\langle a,w\rangle.
$$

Assume that each $a\in A$ is the unique maximizer at some word with every coordinate positive. The word witnessing this hypothesis can be outside the panel.

A finite set $E$ of measured words **determines** $H$ at capacity $m$ if every candidate set $B$ of at most $m$ real profiles matching $H$ on $E$ also matches $H$ on **all** words. Matching means that every candidate scores at most $H(w)$ and at least one attains $H(w)$ at each word in question. Distinct sets can give the same response. For example, adding a profile dominated in every coordinate by an existing profile preserves all maxima.

The **profile cap** $m>k$ limits the size of $B$. The **measurement budget** $n$ limits the number of distinct words in $E$, regardless of their lengths.

## Two tests for a specified panel

The feasible region consists of the individual real profiles that never exceed the response. The [downward hull theorem](TetraStereo/Hull.lean) identifies it as

$$
P=\{x\in\mathbb R^d\mid \langle x,w\rangle\le H(w)\text{ for every word }w\}
=\operatorname{conv}(A)-\mathbb R^d_{\ge0}.
$$

A facet is a maximal nonempty proper face of $P$. The [`spare_facets` theorem](TetraStereo/Radial.lean) says that $E$ determines $H$ if and only if it passes both tests.

1. **Facet test.** For each facet $S$, some $w\in E$ has $S$ as its entire contact set, meaning $S=\{x\in P\mid\langle x,w\rangle=H(w)\}$.
2. **Coordinate test.** For every $a\in A$ and every subset $T$ of the coordinates with $|T|+k\le m+1$, there must be **one word** $w\in E$ such that $a$ strictly beats every other member of $A$ at $w$ and $w_j>0$ for every $j\in T$. The witness may depend on $a$ and $T$.

With exactly one spare slot, $m=k+1$, every pair of coordinates must occur together in a word won strictly by the given profile. Separate wins for individual coordinates do not establish this joint condition. In general the test reaches sets of size $\min(d,m+1-k)$.

The facet test prevents an extra profile from matching the measured upper bounds but exceeding the response elsewhere. The coordinate test prevents a candidate family from replacing an indispensable profile with several profiles that each agree on only some of its winning words. The proof of this second step is in [`spare_iff`](TetraStereo/Capacity.lean).

## The least measurement budget

For $d\ge2$, the theorem [`exact_price`](TetraStereo/Radial.lean) gives the full existence test for a budget $n$. Every facet must be the contact set of a nonnegative integer word. If even one facet lacks such a normal, no finite panel determines $H$. When all facets have such normals, their number $f$ is finite and a determining panel of size at most $n$ exists exactly when

$$
f+k\le n.
$$

One word per facet describes the region, and one everywhere positive strict win per profile completes the panel. For the converse, fix two distinct coordinates. The coordinate test supplies $k$ distinct strict wins positive on both. All $k$ words can be removed while keeping the region unchanged, so at least $f$ other words are necessary. Thus the test for a particular panel depends on $m$, while the minimum size stays constant for all $m>k$.

## Compared targets

The [19 selected declarations](verification/targets.txt) separate the geometric and counting arguments.

- [`remove_strict`, `upper`, `lower` and `sharp`](TetraStereo/Proof.lean) relate determining panels to **complete** panels, whose inequalities alone describe $P$.
- [`reduce`, `indexed` and `finite_facets`](TetraStereo/Facets.lean) reduce a finite description to indispensable rows and identify its rows with the facets. [`all_facets` and `facet_cost`](TetraStereo/Facets.lean) assume a finite description exists.
- [`downward`, `vertices_subset` and `vertices`](TetraStereo/Hull.lean) identify the region and its vertices. [`expose_vertex`](TetraStereo/Radial.lean) gives each vertex a strictly positive integral exposing word, even for input sets containing redundant profiles.
- [`extend_face`, `facets_iff` and `spare_facets`](TetraStereo/Radial.lean) prove the panel criteria without assuming a finite description. The argument follows a ray to the boundary and extends a proper face to a facet.
- [`cuts_finite`, `panel_iff_normals` and `exact_price`](TetraStereo/Radial.lean) establish finiteness of the set of contact sets, the normal criterion and the exact budget.

## Verification

[Challenge.lean](Challenge.lean) specifies the statements with intentional placeholders. [Solution.lean](Solution.lean) imports the proofs independently. The [Comparator report](verification/report.json) records the results for Lean, NanoDa and con-ron. The [replay log](verification/checker.log) covers the local proof modules and Solution. Run `sha256sum -c SHA256SUMS` in this directory to check the files.

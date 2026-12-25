# Graviterra · Two six-profile lists attain the factor of two

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Independent statements](Challenge.lean)

**A list can pass every strict-win and span test at budget $n$ and still be indistinguishable from a different list through budget $2n-1$.** Section 9 of *One more copy* gives two such lists for every integer $n\ge 12$. Both have six profiles on four probes. Each requires budget $2n$ for exact recovery against lists of at most six profiles.

## Two lists and a separating word

A profile is a vector of four real scores. Its score on a nonnegative integer count vector $p$ is the dot product. The observed value is the largest score in the list. Write $b=\sum_i p_i$, $x=p_1-p_3$ and $y=p_2-p_3$, numbering the coordinates from one.

Both lists contain the four linear scores $2n(\pm x\pm y)-2b$, with independent choices of signs. Add the pair $\pm(x+y)$ to the first list and $\pm(x-y)$ to the second. [Graviterra.Double.maxima](TetraStereo/Six.lean) identifies their maxima for every natural $n$ and every count vector. With $C=2n(|x|+|y|)-2b$, they are
$$
H_+(p)=\max(C,|x+y|),\qquad H_-(p)=\max(C,|x-y|).
$$

For $n\ge12$, **Graviterra.Double.agreement** gives equality at every cost $b<2n$. When $|x|+|y|\le1$ the two absolute values agree. Otherwise the four common profiles dominate both extra pairs below cost $2n$. **Graviterra.Double.disagreement** exhibits a word of cost $2n$ with values two and zero. The proof takes $p=(1,1,0,2n-2)$, where $x=y=1$ and $C=0$.

## What the two budgets require

At each budget we observe every word up to that cost, including the zero word. [Ratio.lean](TetraStereo/Ratio.lean) gives the remaining statements for either list and $n\ge12$.

- **Readiness** requires each profile to attain a unique maximum on some word and all words on which that profile attains the maximum, including ties, to span $\mathbb R^4$. **Graviterra.Double.six_ready** proves readiness at $n$.
- **Determination** requires every competing list of at most six real profiles with the same observed maxima to equal the original up to reindexing. **Graviterra.Double.exact_ratio** proves that there are six entries, the least readiness budget is $n$ and the least determining budget is $2n$.

Each list is a competitor for the other below $2n$. The separating word proves they cannot differ only by a permutation. Conversely, the [doubling theorem](TetraStereo/Clique.lean) gives determination by $2R$ whenever readiness holds at $R$. Applying it at $n$ proves sufficiency. Applying it at any smaller $R$ would contradict the two-list obstruction.

## Sources and verification

The projected integer calculations in [Sharp.lean](TetraStereo/Sharp.lean) also appear in [04-composition](../04-composition/README.md). The doubling argument is shared with [04-budgets](../04-budgets/README.md). This project transfers both arguments to the two explicit lists of real profiles.

Michael J Reale directed the Graviterra research. ChatGPT Astra contributed to the mathematics, formalization and writing. Codex assisted with the Lean port, checking and exposition. The [metadata](formalization.yaml) records the contributors and related work.

[Solution.lean](Solution.lean) imports the proofs separately from the statement placeholders in [Challenge.lean](Challenge.lean). The [saved Comparator report](verification/report.json) records acceptance by Lean, NanoDa and con-ron. The [separate replay](verification/README.md) retained dependency caches.

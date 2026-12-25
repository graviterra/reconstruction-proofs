# The geometric criterion for parity extremizers

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Independent statements](Challenge.lean)

**When can a family of rivals reach the bound $2^d-2$?** The answer is geometric. One needs a count vector for each rival, the zero vector and one later word. Together they must represent every parity class, leave no additional lattice point in their convex hull and separate the rival directions. The cost of the later word also controls the deadline for a strict win.

## Two extrema for the same budget

On $d$ probes a word is a vector $x$ of nonnegative integer counts. Its cost $|x|$ is the coordinate sum. At budget $N$, affordable words have costs from $1$ to $N$. Each label has a real score row. The root beats rival $i$ strictly when $g_i\cdot x>0$, where $g_i$ is the root's row minus that rival's row.

A **minimal premise** blocks every strict root win on affordable words, yet deleting any one rival permits such a win. Thus each rival has an affordable witness on which it ties or beats the root and the root strictly beats every other rival. **Graviterra.Frontier.premise_iff** identifies the word and count formulations.

- $H(d,N)$ is the supremum of the numbers of rivals in finite minimal premises.
- $J(d,N)$ additionally requires each rival to beat the root strictly on its own witness and the root to beat everyone strictly on some word of cost exactly $N+1$.

Section 10 permits a rival's outright win and its deletion witness to occur on different words. The Lean condition for $J$ is stronger for a fixed table. [Graviterra.Frontier.strict_exit](TetraStereo/Extremal.lean) turns a minimal premise with a win at $N+1$ into a system of the same size with strict private witnesses. As in Section 12, a small downward shift of the gains preserves the necessary positive comparisons and makes private ties strict. The table may change.

## The criterion and its deadline

For $d\ge2$, **Graviterra.Frontier.upper_limit** gives $J(d,N)\le H(d,N)\le 2^d-2$. Set $m=2^d-2$, so $m\ge2$. Choose $m$ contacts $w_i$ with $1\le|w_i|\le N$ and another count $q$ with $T=|q|>N$. Put $D=\{0,q\}\cup\{w_i\}$. The criterion asks for three properties.

1. Every coordinatewise parity pattern occurs in $D$. With $m+2=2^d$, each occurs exactly once.
2. The real convex hull of $D$ contains no other lattice points.
3. Each normalized contact $w_i/|w_i|$ lies outside the convex hull of $q/T$ and the other normalized contacts.

[Graviterra.Criterion.hull_iff](TetraStereo/Reverse.lean) identifies the supporting inequalities with real convex hull membership for any finite count set. [Graviterra.Criterion.primal_iff](TetraStereo/Primal.lean) replaces the third condition by a linear form for each contact, zero there and strictly positive on every other contact and on $q$.

| Existence of a minimal premise of size $m$ | Required configuration | Compared statements |
| --- | --- | --- |
| No deadline | Any $T>N$ | `characterization`, `Frontier.H_iff` for $H=m$ |
| A strict root win by $R$ | $N<T\le R$ | `deadline` |
| A strict root win at $N+1$ | $T=N+1$ | `next_cost`, `Frontier.J_iff` for $J=m$ |

[Graviterra.Criterion.forward](TetraStereo/Proof.lean) starts from a minimal premise of size $m$. Relaxing the gains produces contacts and a configuration with $T\le2N$. Every deadline met by the original gains is at least $T$. This bounds the cost in the new configuration. For example, at $d=2$ and $N=1$, the two opposite gains $(1,-1)$ and $(-1,1)$ form a minimal premise but the root never beats both. Conversely, for the supporting forms of a configuration, [Graviterra.Criterion.noEarlier](TetraStereo/Reverse.lean) excludes every positive-cost win before $T$, and **reverse** gives a minimal premise with a win by $T$.

## Which budgets attain the bound?

[Graviterra.Frontier](TetraStereo/Numbers.lean) gives the following values. In the two offset families, $a,b,c$ are arbitrary nonnegative integers.

| Probes | Budget | Result | Statement |
| --- | --- | --- | --- |
| $d=2$ | $N>0$ | $J=H=2$ | `two` |
| $d=3$ | $N\ge3$ | $J,H\ge5$ | `three_lower` |
| $d=4$ | $N=29+11a+7b+3c$ | $J=H=14$ | `all_four` |
| $d\ge5$ | $N=9d+11+11a+7b+3c$ | $J=H=2^d-2$ | `all_offsets` |
| $d\ge4$ | $N\ge9d+20$ | $J=H=2^d-2$ | `every_rank_one` |

These are sufficient budgets. The comparison excludes the general transport proof in Section 21 and the matching three-probe upper bound of five in Section 22. It extends the geometric equivalence in Section 23 to $d\ge2$ and to arbitrary deadlines. The constructions in Sections 24–26 supply the higher-dimensional examples. The paper numbers the winning cost $T=N+1$ and orders the three offsets as $3,7,11$.

## Sources and verification

[Geometry.lean](TetraStereo/Replication/Geometry.lean) incorporates the Graviterra contact, parity, win and descent proofs, with the source modules named inline. [04-limits](../04-limits/README.md) shares the [finite premise definitions](TetraStereo/Uniform.lean).

Michael J Reale directed the Graviterra research. ChatGPT Astra contributed to the mathematics, formalization and writing. Codex assisted with the Lean port, checking and exposition. The [metadata](formalization.yaml) records the contributors and related work.

[Solution.lean](Solution.lean) imports the proofs separately from the statement placeholders in [Challenge.lean](Challenge.lean). The [saved Comparator report](verification/report.json) records acceptance by Lean, NanoDa and con-ron. The [separate replay](verification/README.md) retained dependency caches.

# Rigidity of the first wins at even budgets

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

For integers $B\ge k\ge1$, take $k+1$ probes. A word records how many times
each probe is used. Its cost is the sum of these nonnegative integer counts.
Sections 17 and 18 of Paper 4 give a construction in which **no word wins
through cost $2B$ and exactly $k$ words win at cost $2B+1$**. The winning
count vectors are linearly independent. All $2^{k+1}-(k+1)$ rivals are needed
to prevent an earlier win.

For example, with $k=B=2$, the five rivals block every word of cost at most
four. The only wins of cost five are $(2,1,2)$ and $(2,0,3)$. What forces
these particular words is a set of comparisons at seven specified points.

## Two families of contacts

Write a signed point as $(h,z)\in\mathbb Z\times\mathbb Z^k$, with indices
$0,\ldots,k-1$ for $z$. Its cost is $Bh+\sum_i z_i$.
Let $e_j$ denote a unit vector and $\mathbf1_S$
the indicator of a subset $S$ of the indices. Each contact belongs to one
rival. The two families are indexed separately, even for the same $S$.

| Point | Indices | Signed coordinates | Cost |
|---|---|---|---|
| Cube contact $C_S$ | Every subset $S$, including the empty set | $(1,\mathbf1_S)$ | $B+\lvert S\rvert$ |
| Second contact $D_S$ | Subsets with $\lvert S\rvert\ge2$ | $(2,2e_{\min S}-\mathbf1_S)$ | $2B+2-\lvert S\rvert$ |
| Prescribed win $W_j$ | Each index $j$ | $(2,e_j)$ | $2B+1$ |

Thus $D_S$ has a $+1$ at the least index in $S$, a $-1$ at every other
index in $S$ and zeros outside $S$. For $k\ge1$, set $s_0=B-k$ and $s_i=1$
for $i>0$. The physical counts are

$$
P_B(h,z)=(h,z+hs),\qquad \sum_i P_B(h,z)_i=Bh+\sum_i z_i.
$$

When $B\ge k$, all the listed points give nonnegative counts. In particular,
a negative entry in $D_S$ can occur only at an index greater than zero,
where the shift adds two.

## Which comparisons force the wins?

Write $A_a$ for rival $a$'s contact. A real additive gain $g_a$ measures
the candidate's score minus rival $a$'s score. A **win** at $p$ requires
$g_a(p)>0$ for every rival. A single tie prevents a win.

For [physical_rigid](TetraStereo/Physical.lean#L140), take any such family
of additive maps on the integer count lattice. For **each** rival $a$ require

1. $g_a(P_B(A_a))\le0$ at its own contact,
2. $g_a(P_B(A_b))>0$ at **every** other contact $b\ne a$, across both families,
3. $g_a(P_B(W_j))>0$ at **every** prescribed win $j$.

Then for $B\ge k\ge1$ and every nonnegative integer vector $p$ of total
count **at most $2B+1$**, the candidate wins if and only if $p=P_B(W_j)$
for some $j$. The theorem classifies wins only through this cutoff.

[rigid](TetraStereo/Rigidity.lean#L209) proves the signed version for $k\ge0$,
$B>0$ and $B\ge k$. Impose the same three signs directly at $A_a$, $A_b$
and $W_j$ on additive maps from the signed lattice to the reals. For
$h\ge0$ and $Bh+\sum_i z_i\le2B+1$, all gains are positive if and only if
$(h,z)=W_j$ for some $j$. The entries of $z$ may be negative.

If $h_a$ is the height of $A_a$, the proof replaces the gain at $(h,z)$
by $h_a g_a(h,z)-h g_a(A_a)$. This vanishes at $A_a$, is nonnegative at
every contact and preserves strict wins of nonnegative height.
Zero, the contacts and the prescribed wins represent every parity class.
Taking the midpoint with the
matching representative preserves integrality, the cost bound and positivity
of the adjusted gains. Unless the two points coincide, this decreases the
sum of absolute distances to $(1,0)$. A comparison of adjacent cube contacts
rules out a final step from a different point to a prescribed win.

## Realizing the comparisons with integer scores

For every $k\ge0$, [expose](TetraStereo/Expose.lean#L232) constructs
integer-valued additive gains on the signed lattice. Each row is **zero**
at its own contact and strictly positive at every other contact and every
$W_j$. In [strict_rows](TetraStereo/Expose.lean#L256), replacing each gain
$g_a(h,z)$ by $3g_a(h,z)-h$ makes it **strictly negative** at its own
contact. All the required positive values stay positive because the
original margins are at least one and the listed heights are at most two.

[count](TetraStereo/Physical.lean#L19) gives
$\#\mathrm{Team}(k)+k+1=2^{k+1}$ for every $k\ge0$. The first family uses
all $2^k$ subsets and the second omits the empty set and the $k$ singletons.
[rank](TetraStereo/Physical.lean#L120) proves that the $k$ vectors $P_B(W_j)$
are linearly independent over the reals for every integer $B$ and every
$k\ge0$, even without the budget hypotheses.

Finally, [sharp](TetraStereo/Physical.lean#L194) combines the count and
independence results for $B\ge k\ge1$ with one table of nonnegative integer
score rows. The candidate and all rivals score by dot product with the
counts. At $P_B(A_a)$, whose cost lies between $1$ and $2B$, rival $a$
strictly beats the candidate and the candidate strictly beats every other
rival. Removing $a$ therefore opens a win within budget. With all rivals
present, the only wins among nonnegative counts through $2B+1$ are the
$k$ prescribed vectors, each of total count exactly $2B+1$.

The proof uses explicit integer forms and an integral midpoint descent. It establishes the construction and rigidity directly, without the intermediate cone and auxiliary-cut lemmas in the paper. The rank upper bound belongs to the separate finite-budget geometry proof. The numerical table in Section 19 is outside this comparison.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

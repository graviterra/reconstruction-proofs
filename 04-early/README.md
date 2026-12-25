# Graviterra · Simultaneous next wins, normalized frequencies and affine rank

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [13 statements](Challenge.lean)

**Can a candidate blocked on every short test win on many longer tests at once?** Take three probes and budget one. Give the candidate, called the root, scores $(2,2,2)$. Give each of three rivals a 3 on a different probe and zero on the other two. On each single probe one rival beats the root and the others lose to it. On every pair of distinct probes the root scores 4 and no rival scores above 3. Repeating a single probe still favors its original winner.

The same pattern is possible with the maximum number of essential rivals whenever the budget is smaller than the number of probes.

## What the two extrema count

A word on $d$ probes is a vector $x$ of nonnegative integer counts. Repetitions are allowed. Its cost $|x|$ is the sum of its coordinates. A word is affordable at budget $N$ if $1\le |x|\le N$. Each label has a real score row and scores its dot product with $x$. Let $g_i$ be the root's row minus rival $i$'s row. The root wins strictly when every gain $g_i\cdot x$ is positive.

A **minimal premise** (`Premise`) is a family of rivals satisfying two conditions.

1. On each affordable word some rival ties or beats the root.
2. For each rival $i$ there is an affordable word where the root strictly beats all rivals except possibly $i$. Deleting $i$ therefore permits a strict root win. On this witness $i$ may tie the root or beat it.

$H(d,N)$ is the largest size of such a finite family. For $J(d,N)$, the predicate `Exits` also requires a **private strict win** for each $i$. On a single affordable word, $i$ must strictly beat the root and the root must strictly beat every other rival. In addition the root must win strictly against everyone on some word of cost exactly $N+1$. Both definitions take suprema in the natural numbers, assigning zero to an empty set of sizes.

### Why the private word matters

Section 10 of the paper asks that each rival win outright by budget $N$, potentially on a different word from its deletion witness. Lean's requirement is stronger for a fixed table. For example, take $N=1$, root $(0,0,0)$ and rivals $(0,-1,2)$ and $(-2,1,1)$. They block all three probes and both are essential. Each wins outright somewhere, and the root wins on $(1,1,0)$. Yet the first rival only ties on its deletion witness, and where it wins outright the second rival also beats the root.

The two requirements give the same extremal size when the table may change. As in Section 12, subtract a common small positive number from every entry of every gain row. The positive gains needed at finitely many deletion witnesses and at the next root win stay positive. Each nonpositive gain at a deletion witness becomes negative because its word has positive cost. All affordable words remain blocked. Conversely, private strict wins already give the outright victories of Section 10. This explains the correspondence with the paper. The Lean definition of $J$ uses `Exits`. The shift argument here explains why the two extrema agree and is separate from the 13 compared statements.

## One table for every choice of distinct probes

The first five statements are in [AllWins.lean](TetraStereo/AllWins.lean).

- **`simultaneous_extension`** starts from any finite minimal premise. On the same probes there is a new minimal premise with at least as many rivals in which the root strictly wins on the indicator of every set of $N+1$ probes. These are precisely the squarefree words of cost $N+1$, using each selected probe once. The proof chooses a blocking row for each affordable word, increases gains on probes that word omits and removes redundant rows. Both the rows and their index set can change. When $d\le N$ there is no such indicator, so the simultaneous conclusion is vacuous.
- **`maximum_attained`** gives a finite real table attaining $H(d,N)$ for every pair of nonnegative integers $d,N$. If either is zero, no word is affordable. The empty premise then attains zero.
- **`simultaneous_natural`** gives $J(d,N)=H(d,N)$ for $N<d$. One table with nonnegative integer scores for the root and exactly $H(d,N)$ rivals gives every squarefree win just described. Some rival strictly beats the root on each affordable word, and every rival has a private strict win. The table may depend on $d,N$. At $N=0<d$ there are zero rivals, so all one-probe words are wins by vacuity.
- **`single_probe_permanent`** needs one probe and $N>0$. If every affordable word is blocked, a **single rival** ties or beats the root at every repetition count, including zero. Its gain at one repetition is nonpositive and remains so under multiplication by any nonnegative count. This needs neither minimality nor finitely many rivals.
- **`single_probe_exact`** gives $H(1,N)=1$ and $J(1,N)=0$ for $N>0$. A single tying rival realizes the first value. No system, even with an arbitrary rival index type, satisfies `Exits` here. The zero for $J$ is the supremum of an empty set.

## Which frequency families attain the maximum?

For each affordable word put $f(x)=x/|x|$. Let $S$ be the finite set of all frequencies available at budget $N$. In [Frequency.lean](TetraStereo/Frequency.lean), **`frequency_normalized`** says that $f(x)$ has nonnegative coordinates summing to one. By **`frequency_score`**, the gain at that frequency is the average gain per probe, $g_i\cdot f(x)=(g_i\cdot x)/|x|$.

Select a finite indexed family of affordable words $v_i$. Its frequencies are **barycentrically empty** if every convex combination of the **selected frequencies** that lands anywhere in $S$ uses exactly one positive weight. In symbols, whenever

$$
b_i\ge 0,\qquad \sum_i b_i=1,\qquad \sum_i b_i f(v_i)=f(x)
$$

for an affordable $x$, exactly one $b_i$ is positive. This includes the case where $f(x)$ is itself selected. It rules out both repeated frequencies and any selected frequency that is a mixture of the others.

- **`normalize_iff`** gives the equivalent count criterion (`Thin` with all indices allowed). Every expression of an affordable count vector $x$ as $\sum_i a_i v_i$ with nonnegative real coefficients uses just one positive coefficient. The change of weights $b_i=a_i|v_i|/|x|$ preserves the set of positive indices. The inverse change is $a_i=b_i|x|/|v_i|$.
- **`frequency_hull`** says that for a barycentrically empty family, an available frequency lies in the real convex hull of the selected frequencies if and only if it is selected.
- **`frequency_maximum`** identifies $H(d,N)$ with the greatest size of a barycentrically empty family, including attainment.

The hull intersection alone is weaker. With two probes and budget two the grid consists of $(1,0)$, $(0,1)$ and their midpoint. Selecting all three leaves no extra grid point in the hull. The midpoint is a half-and-half mixture of the endpoints, so the triple fails barycentric emptiness. An endpoint and the midpoint do qualify, giving $H(2,2)=2$.

## Rank of the first winning layer

In [Affine.lean](TetraStereo/Affine.lean), **`winning_layer`** says that under the minimal-premise conditions every strict root win of positive cost at most $N+1$ has cost exactly $N+1$. The set $W$ of these winning count vectors may be empty.

**`mass_rank`** applies to any nonempty set of real vectors in finite dimension having the same nonzero coordinate sum. Their linear rank equals their affine dimension plus one. All differences have sum zero, and any one vector supplies the additional dimension.

For a finite minimal premise with $r$ rivals on $d$ probes and **nonempty** $W$ of affine dimension $a$, **`affine_penalty`** gives

$$
\operatorname{rank}_{\mathbb R}(W)=a+1,\qquad
r+a+1\le 2^d-1,\qquad r\le 2^d-a-2.
$$

Here $a$ is the dimension of the real span of differences of winning vectors. An empty layer has linear rank zero and gives no such extra dimension.

## Sources and verification

These results cover parts of Sections 10–12, 16 and 22 of *One more copy*. Section 11 places the frequency maximum in the context of the discrete Helly theorem. [Parity.lean](TetraStereo/Parity.lean) adapts the Graviterra contact, parity and rank proofs. The companion projects [04-limits](../04-limits/README.md) and [04-natural](../04-natural/README.md) share the finite premise and integer score developments. The general asymptotics and eventual maxima for several probes lie outside these 13 statements. No equality of $J$ and $H$ for all budgets is claimed.

Michael J Reale directed the research. ChatGPT Astra contributed to the mathematics, Lean proofs and paper. Codex assisted with the Lean port, checking and exposition. See the [metadata](formalization.yaml) for credits and earlier work. The project uses the [Apache 2.0 license](LICENSE).

[Comparator](comparator.json) compares the independent statements, which have intentional proof placeholders, with the proofs imported by [Solution.lean](Solution.lean). The [saved local report](verification/report.json) records acceptance by Lean 4.37.1, NanoDa and con-ron with allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The [separate replay](verification/README.md) retained dependency caches. These checks establish the selected formal statements. No independent human peer review or priority is claimed.

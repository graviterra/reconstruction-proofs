# Graviterra · Independent composition, decoding panels and first wins

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition of 23 December 2026](https://github.com/graviterra/mathematics/blob/745a5884f87fa2700db12fd504e9700f496f7d20/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [17 statements](Challenge.lean)

A test reports the highest score among a fixed list of alternatives. Which alternatives must be present? How many tests determine the entire list? How long can an alternative stay hidden before it wins?

For $k$ strictly exposed real profiles in dimension $d\ge 2$, **$kd$ carefully chosen measurements recover the list** against competitors with at most $k$ profiles. One extra slot can make even prediction of all future maxima impossible from any finite panel. A different question asks how long the tests must be when we take every test up to a given cost. Here a factor of two is sharp.

## When hidden labels have least generators

A closure $C$ sends a finite set $A$ to a finite superset, preserves inclusion and satisfies $C(C(A))=C(A)$. Call $D$ closed when $C(D)=D$. **Anti-exchange** says that if $x,y$ are outside $C(A)$ and adding either one puts the other in the closure, then $x=y$.

[Classification.lean](TetraStereo/Classification.lean) gives two equivalences.

- **`Replication.antiExchange_iff_leastBases`** says that anti-exchange holds exactly when every closed $D$ has a least generator. This is a set $B$ with $C(B)=D$ contained in every $A$ with $C(A)=D$. The ground set may be infinite, and $C(\varnothing)=\varnothing$ is unnecessary here.
- **`Replication.independent_iff_antiExchange`** assumes a finite ground set $X$ and $C(\varnothing)=\varnothing$. Anti-exchange then holds exactly when a single table of nonnegative integer weights $f(i,x)$ realizes $C$ as follows. Each subset $i$ of $X$ indexes a probe. A word $w$ is a finite list of probes, with repetitions allowed. Keep the same label $x$ throughout and score it by $2^{\sum_{i\text{ in }w} f(i,x)}$, counting each occurrence. Scores are positive, the empty word scores one and concatenation multiplies scores. Distinct labels have different scores on some word. Membership $x\in C(A)$ means that **on each word** some member of $A$ ties or beats $x$. The member may vary with the word. Testing only one-letter words with that same table gives exactly the same closure.

Taking powers of two preserves comparisons of the additive totals in Section 1 of the paper. The realization is an existence result. It does not say that single probes suffice for every given score table.

## What forces one point?

For any real score function $s(x,w)$, observe values $H(w)$ on a nonempty finite panel $E$. A point is feasible if $s(x,w)\le H(w)$ throughout $E$. The observed face $F_w$ consists of the feasible points attaining equality at $w$. A finite catalogue matches the observations if all its points are feasible and it meets every face.

In [Panels.lean](TetraStereo/Panels.lean), **`Graviterra.Panels.forced_iff`** says that $a$ belongs to every matching nonempty finite catalogue, with no size limit, exactly when some $F_w\subseteq\{a\}$. For realizable data this means $F_w=\{a\}$. If a face is empty, no catalogue matches and every $a$ passes both tests vacuously. Conversely, if every face is nonempty, picking one point per face realizes the data.

**`Graviterra.Panels.positive_certificate`** uses a finite collection of scores that jointly distinguish points. Suppose every member of a finite catalogue scores at most as much as $a$ on each test. If one member attains $a$'s weighted sum with every weight strictly positive, all the inequalities for that member are equalities. Hence $a$ is in the catalogue. For example, coordinate maxima 3 and 5 and a maximum of 8 for their sum force the point $(3,5)$.

## How many measurements recover a list?

In [Capacity.lean](TetraStereo/Capacity.lean) a profile is a row $a\in\mathbb R^d$ and a word is a nonnegative integer count vector $w$. Its cost is the sum of its coordinates. The score is $a\cdot w$. A row is **tight** on $w$ when it attains the list maximum $H(w)$, including ties. A **strict win** means that it beats every other row.

Take a finite list $A$ of $k$ rows, each winning strictly somewhere. The exposing words need not belong to a proposed panel. Matching a panel requires both that no competitor exceed the measured bounds and that some competitor attain each bound.

- **`Graviterra.Capacity.capacity`** assumes $d\ge 2$. It gives a $k$ by $d$ array of words with every coordinate positive, with $d$ strict wins for each row. Every matching list of size at most $k$ equals $A$ up to a permutation. The panel may depend on $A$. This counts entries in a certificate and does not bound the cost of finding it.
- **`Graviterra.Capacity.no_ties_lower`** proves the matching lower bound of $kd$ entries when each measured word has a unique winner in $A$. Ties outside the panel are allowed. Even the weaker demand that every matching list of length exactly $k$ use only rows from $A$ suffices for this lower bound. It does not require $d\ge 2$.

The next two necessary conditions use the same weaker demand on length-$k$ lists, with $A$ realizing the panel values. They allow measured ties.

- **`Graviterra.Capacity.tangent`** fixes any row $a$. If a vector $v$ satisfies $v\cdot w\le 0$ on every measured word tight for $a$ and $v\cdot w=0$ on every measured strict win for $a$, then $v=0$. Otherwise a small movement of $a$ would preserve the data.
- **`Graviterra.Capacity.needed`** assumes $d\ge 1$. Every row must have a measured strict win. Its measured tight words determine it uniquely among all real profiles, equivalently those words span $\mathbb R^d$.

## What changes with a spare slot?

Now let $A$ be a nonempty **set** of $k$ profiles, let $H$ be its actual maximum on every word and fix a competitor limit $m>k$. Assume **each member of $A$ wins strictly on some word with every coordinate positive**. This word need not be measured.

**`Graviterra.Capacity.spare_iff`** characterizes when every set of at most $m$ profiles matching a finite panel $E$ must give all the same word maxima. Both of the following conditions are necessary and together they suffice.

1. Every real profile $x$ satisfying $x\cdot w\le H(w)$ for every $w\in E$ satisfies that bound on **all** words.
2. For each $a\in A$ and each coordinate subset $T$ of size at most $m+1-k$, some **single** measured word is a strict win for $a$ among $A$ and is positive on every coordinate of $T$. It may use other coordinates too. This includes the empty subset.

The conclusion concerns prediction. Redundant profiles may be invisible. The exposure assumption matters for necessity. In one dimension $\{0,1\}$ has maximum $n$ at every count $n$, which the measurement at count one determines. Yet row zero has no strict win.

**`Graviterra.Capacity.spare_root_two`** gives a failure of the first condition. For the profiles $(1,0)$ and $(0,\sqrt 2)$ the maximum at $(i,j)$ is $\max(i,j\sqrt 2)$. For every finite panel there is a third real profile below or at all measured bounds but strictly above this maximum on some word with $j>0$. Adding it preserves the observations. Thus no finite panel determines all maxima with three slots.

## Why twice the cost is sufficient and sometimes necessary

**`Graviterra.Panels.doubled`** allows arbitrary real scores on a set of tests $E$, even an infinite set. Each row $A_i$ must win strictly at a chosen $p_i\in E$, and agreement with its scores on all its tight tests in $E$ must identify $A_i$ among all points. For every point $x$ and $w\in E$, require

$$
s(x,p_i+w)=s(x,p_i)+s(x,w).
$$

This is the only additivity needed. A competitor with at most as many rows that matches on $E$ and on every such sum is the same list up to permutation. A single competitor row cannot realize the chosen exposures of two different original rows. Its score on the sum would exceed the observed maximum. The size limit then assigns one row to each exposure. Pairing that exposure with each tight test identifies the assigned row.

For linear scores take all words of positive cost through $n$. If each row wins strictly somewhere by $n$ and its tight words through $n$ span, all required pairs cost at most $2n$. Together with `needed` this bounds the least determining budget between the first budget meeting those two conditions and twice that budget, for strictly exposed lists in positive dimension.

### Two six-row lists in four dimensions

[Sharp.lean](TetraStereo/Sharp.lean) works with integer $n\ge 12$. Write a count vector as $(x+z,y+z,z,t)$, with nonnegative entries and positive cost $b=x+y+3z+t$. The variables $x,y$ may be negative. Both lists contain the four linear scores

$$
2n(sx+uy)-2b,\qquad s,u\in\{-1,1\}.
$$

Their common maximum is $C=2n(|x|+|y|)-2b$. Add the pair $\pm(x+y)$ to one list and $\pm(x-y)$ to the other.

- **`Graviterra.Double.cutoff`** proves $\max(C,|x+y|)=\max(C,|x-y|)$ for all integers $x,y,b$ with $b<2n$. At $(1,1,0,2n-2)$ the maxima are 2 and 0. For $b<n$ and $|x|+|y|>0$ both extra magnitudes are at most $C$. At $x=y=0$ the extras tie each other. Thus no extra row wins **strictly** before $n$, although the extras already tie for the maximum at $(0,0,0,1)$.
- **`Graviterra.Double.sign_winner`** needs only $n>0$. If $sx>0$, $uy>0$ and $|x|+|y|<C$, that signed common row attains $C$ and strictly beats every other common row and both extra pairs.
- **`Graviterra.Double.common`** supplies such words for each sign choice by cost $n$, spanning all four dimensions. They are strict wins in both lists.
- **`Graviterra.Double.extra`** gives a strict win by $n$ for every extra row $sx+uy$ in its own list. Its tight words by $n$, where $sx+uy\ge 0$ and $sx+uy\ge C$, span all four dimensions. The span tests use the equivalent statement that the only linear form vanishing on these words is zero.

Each list therefore meets the strict-win and span conditions first at $n$. The first differing maximum occurs at exactly $2n$.

## How many rivals can keep a root hidden?

In [Proof.lean](TetraStereo/Proof.lean) each of $r$ rivals has a real gain row $g_i$ equal to the root's scores minus the rival's scores on $d$ probes. The root wins when every $g_i\cdot w>0$. Suppose every word of cost 1 through $N$ is blocked by some rival tying or beating the root, and deleting any single rival permits a root win in that budget. Let $W$ be all winning count vectors of cost exactly $N+1$.

**`Graviterra.Panels.rank_budget`** gives

$$
r\le \sum_{j=1}^{\min(N,d)}\binom dj,\qquad
r+\operatorname{rank}_{\mathbb R}(W)\le 2^d-1.
$$

The rank is the dimension of the real linear span, zero for an empty layer. Even when $W$ is empty, $r\ge 2$ implies $r+1\le 2^d-1$. The proof counts distinct nonzero parities of contact vectors and reserves enough further parities to span the wins.

**`Graviterra.Panels.fourteen_rivals`** constructs fourteen integer gain rows on four probes for every choice of nonnegative integers $a,b,c$. Put $T=30+11a+7b+3c$. The root wins strictly at a vector of cost $T$ with all four coordinates positive. Each rival has a positive-coordinate witness of smaller positive cost where it strictly beats the root and the root strictly beats every other rival. For $a=b=c=0$ the [construction](TetraStereo/Replication/Geometry.lean) gives the winning vector $(11,7,3,9)$.

For **every signed integer vector** with coordinate sum in $(0,T]$, the fourteen gains are nonzero and pairwise distinct. The displayed construction's winning vector for the chosen parameters is the only vector in this range with all gains nonnegative. Individual coordinates may be negative and arbitrarily large in magnitude. In particular, for ordinary nonnegative counts there are no ties at costs 1 through $T$, no root win at positive cost below $T$ and exactly one winning count vector at $T$.

## Sources and verification

These results cover parts of Sections 1, 2, 4, 5, 8–10, 12, 16, 22, 23 and 26 of *One more copy*. Section 1 cites Richter and Rogers on representations and Kempner and Levit on unique generation. The [metadata](formalization.yaml) identifies the earlier Graviterra proofs adapted here. The panel construction uses integral perturbations and ordered slopes. The comparison treats spare capacity by word inequalities. The paper's sharp point-certificate counts, exact savings from ties, facet formulation, asymptotic estimates and higher-dimensional constructions lie outside these 17 statements.

Michael J Reale directed the research. ChatGPT Astra contributed to the mathematics, Lean proofs and paper. Codex assisted with the Lean port, checking and exposition. The project uses the [Apache 2.0 license](LICENSE).

[Comparator](comparator.json) compares the independent statements, which have intentional proof placeholders, with the proofs imported by [Solution.lean](Solution.lean). The [saved local report](verification/report.json) records acceptance by Lean 4.37.1, NanoDa and con-ron with allowed axioms `propext`, `Classical.choice` and `Quot.sound`. The [separate replay](verification/README.md) retained dependency caches. These checks establish the selected formal statements. No independent human peer review or priority is claimed.

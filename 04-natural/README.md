# Sharp stabilization and integer realization for two probes

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 24 December 2026

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Statements](Challenge.lean) · [Verification](verification/README.md)

A candidate row $(p,q)$ scores $xp+yq$ at counts $(x,y)$, where $x,y$ are nonnegative
integers and the cost $x+y$ is positive. The candidate wins if it strictly beats every
rival. A set of rivals blocks it through budget $N$ if there is no win of cost at most
$N$. The rival preventing a win can depend on the counts. Permanent blockage means
that no counts of any positive cost give a win.

Two exact bounds relate the budget of the tests to the size of the scores.

| Given | Sharp guarantee |
|---|---|
| Integer scores in $[0,H]$, $H\ge 2$ | Testing through cost $2H-1$ decides permanent blockage for every candidate and every rival set. |
| Arbitrary real gains through cost $N$ | The smallest universal upper limit on nonnegative integer scores is $2\max\{N,2N-3\}$, with one candidate row shared by all comparisons. |

For example, with scores at most five the first strict win can require total cost nine.
The candidate $(1,4)$ against $(0,5)$ and $(4,0)$ needs $x>y$ and $4y>3x$,
so its least winning
counts are $(5,4)$. For the inverse problem, matching all comparisons through cost
five can require scores as high as fourteen.

## What carries over to any finite set of probes?

The five theorems in [Natural.lean](TetraStereo/Natural.lean) formalize results from
Sections 10–12 of Paper 4. The fourteen two-probe results below extend them.
For any finite set of probes, a word $w$ lists nonnegative integer counts.
Their sum is the cost and must be positive. A row scores by its dot product with $w$. For real
candidate and rival rows $r,s_i$, write $g_i=r-s_i$. A positive total gain
$g_i\cdot w$ means that the candidate strictly beats rival $i$.

### Integer scores and the next possible win

Given any finite family of real gain rows and any budget $N$, `natural` produces
one candidate and one row per rival, all with nonnegative integer entries. On
every word of cost $1$ through $N$, the integer candidate strictly beats
rival $i$ if $g_i\cdot w>0$ and strictly loses to it if $g_i\cdot w\le0$.
This rule leaves comparisons between rivals unrestricted.

The theorem `realize` assumes two conditions (`Premise`) on the original gains.

1. On every word through $N$, some rival ties or beats the candidate.
2. For each rival $i$, there is a word through $N$ on which the candidate
   strictly beats every rival other than $i$.

One nonnegative integer table then has **all three** properties.

1. On every word through $N$, some rival strictly beats the candidate.
2. Each rival $i$ has a word through $N$ on which it strictly beats the
   candidate and the candidate strictly beats every other rival.
3. On **every** word of cost exactly $N+1$ where the original candidate
   strictly beat all rivals, the integer candidate still strictly beats them all.

Apply `natural` through $N+1$. On the word witnessing the second hypothesis,
only $i$ can block the candidate. Even a tie with $i$ becomes a strict loss.
No win at $N+1$ is assumed to exist. If any exist, all remain first wins.

For example, take $N=1$ and gains $(1,0)$ and $(0,1)$. On each unit word
the candidate ties one rival and beats the other. At $(1,1)$ it beats both.
The integer candidate $(2,2)$ against $(0,3)$ and $(3,0)$ loses to just
one rival on each unit word and still wins at $(1,1)$ by four points to three.

### Permanent blockage and convex domination

For a **nonempty finite** family of real gain rows, `permanent` says that
the candidate is blocked at every cost if and only if there are real weights
$t_i\ge0$ with $\sum_i t_i=1$ such that $\sum_i t_i g_i\le 0$ coordinatewise.
In terms of real score rows, `domination` says that permanent blockage is
equivalent to a convex combination of rivals dominating the candidate.
Substituting $g_i=r-s_i$ gives the condition on each probe $k$,

$$
r_k\le\sum_i t_i s_{i,k}.
$$

The same weights work for all words
even when the blocking rival changes. For instance, the average of $(2,0)$
and $(0,2)$ equals $(1,1)$, so they block $(1,1)$ permanently although
neither rival dominates it alone.

For each fixed finite real score table, `stabilize` gives a single budget
$B$ such that at **every** $m\ge B$ blockage through $m$ is equivalent to
permanent blockage for every candidate and every rival subset, including
the empty set. For each choice admitting a win, keep one winning word.
The largest of their costs, or zero if there are none, suffices. The
two-probe bounds below give the least cutoff uniform over a whole box of
integer tables.

## Which counts can win first?

Return to two probes and nonnegative integer scores. A **first win** has
least cost among all wins. Its counts are coprime (`primitive`), since
dividing out any common factor greater than one would give a cheaper win.
Thus a first win using just one probe costs one.

With the candidate and two rivals in $[0,U]\times[0,V]$, the possible
first wins with both counts positive are exactly (`spectrum`)

$$
\{(x,y)\in\mathbb{Z}_{>0}^2 : x\le V,\ y\le U,\ \gcd(x,y)=1\}.
$$

The reversed bounds $x\le V$ and $y\le U$ need only the rivals to lie in the
box (`mixed_bounds`). The rival family can be arbitrary. Even without a box,
whenever a first win uses both probes, **two distinct actual rivals certify it**
(`certificate`). Every word beating just those two has at least $x$ copies of
the first probe and at least $y$ of the second. This holds in particular for
every win against the whole family (`least_counts`), so a mixed first win is unique.

Here is the argument in [Axis.lean](TetraStereo/Axis.lean). The Euclidean
algorithm splits a coprime mixed first win into two smaller words

$$
(x,y)=(b,a)+(d,c),\qquad ad-bc=1
$$

with nonnegative integer entries. Each smaller word must fail against some rival.
Write $r$ for the candidate and $s_i,s_j$ for these rivals in order. Expressing
each gain in the basis of the two words, and using the fact that a positive integer
margin is at least one, gives

$$
s_{i,0}+a\le r_0,\quad r_1+b\le s_{i,1},\qquad
s_{j,1}+d\le r_1,\quad r_0+c\le s_{j,0}.
$$

With the rival bounds these inequalities force $x=b+d\le V$ and $y=a+c\le U$.
To see why the same two rivals certify minimality, let $\Delta=r-s_i$.
The failure at $(b,a)$ means
$b\Delta_0+a\Delta_1\le 0$. If $(u,v)$ beats rival $i$, then

$$
(au-bv)\Delta_0=a(u\Delta_0+v\Delta_1)-v(b\Delta_0+a\Delta_1)>0.
$$

Since $\Delta_0\ge a>0$, integrality gives $au-bv\ge 1$. The same argument
for rival $j$ gives $dv-cu\ge1$ when $(u,v)$ beats it too. Inverting the determinant-one
matrix gives $u\ge x$ and $v\ge y$.

Conversely, for any positive coprime $x,y$, the candidate $(a,d)$ lies in
$[0,y]\times[0,x]$ and scores $xy+1$ at $(x,y)$ against $(0,x)$ and $(y,0)$.
It beats each by exactly one and no cheaper win is possible (`axial_model`).
If $U,V>0$, all rivals lie in the original box and $(V,U)$ is a first win,
then $U,V$ are coprime, distinct rivals occupy $(0,V)$ and $(U,0)$, and
$V r_0+U r_1=UV+1$ (`forced_corners`).

## Exact stopping rule

A budget $N$ satisfies `Stable` if at every $m\ge N$ blockage through $m$ agrees
with permanent blockage for every finite integer table in $[0,U]\times[0,V]$,
every candidate and every rival subset. This holds exactly when $N$ is at least
the maximum of 1 and all the costs in the displayed coprime set (`stable_iff`).
The 1 covers axial tests. With no rivals any word wins, so budget zero fails
even in the all-zero box. If either side is zero, the cutoff is one.
For positive coprime $U,V$ the answer is $U+V$ (`coprime_box`).
For $U=V=H\ge2$ the corner is excluded but $(H,H-1)$
is available, giving $2H-1$ (`square`). For $H=1$ the answer is two.

For a finite two-probe table of integer scores in $[0,H]^2$ with $H\ge2$,
take **any** $N\ge2H-1$ and a **nonempty** rival subset. By `finite_domination`,
blockage through $N$ is equivalent to a convex combination of those rivals
dominating the candidate in both coordinates. This is the permanent criterion
above decided by finitely many words. At $H=5$ the opening example shows why
cost eight can be too early. The rivals block through eight, yet the win at
cost nine rules out every such convex combination.

## Exact score range for a finite budget

Start with real gain rows, one per rival. Each gain is the candidate score minus
that rival's score, coordinate by coordinate. We want integer scores such that
every positive total gain through cost $N$ remains positive and every zero or
negative total becomes strictly negative. Comparisons among rivals are unrestricted.

Put $K=\max\{N,2N-3\}$. For any family of real two-probe gains, even an infinite
one, `shared_root` gives the same candidate $(K,K)$ and nonnegative integer
rival scores in $[0,2K]$. The proof in [Palette.lean](TetraStereo/Palette.lean)
uses the order of the frequencies $x/(x+y)$. For $N>0$ and a row with positive
first gain and nonpositive second gain, choose a winning word $(p,q)$ of smallest winning
frequency and a losing or tied word $(s,t)$ of largest nonwinning frequency.
Represent axial directions by unit words. The combined word lies strictly between
those two directions, so the integer gain $(q+t,-p-s)$ gives the required signs.
Each coordinate sum is at most $K$. With an axial word this follows from the unit
normalization. For two mixed words each coordinate is at most $N-1$, and equality
in the same coordinate for both would make the words identical. Swapping probes
handles the reverse orientation. Constant signs and the empty budget are separate
cases.

For each $N$, `sharp_palette` gives **two opposite gains with no ties on the
tested words** for which a realization in $[0,H]^2$ exists exactly when
$H\ge2K$, even if the candidate can be chosen freely. For $N\ge3$, put
$m=N-2$ and take $(2m+1,-2)$ and its negative. The
words $(1,m)$ and $(1,m+1)$ have opposite signs for each row. In an integer
realization the margins on those words differ by at least two. Consequently
one rival's first score must be at least $2m+1$ below the candidate's and the
other's at least $2m+1$ above. The range must span at least $4N-6$. For $N=1,2$,
use $m=N-1$ and the words $(1,m)$ and $(0,1)$ to force a span of $2N$.
In both cases a tie would require $(2m+1)x=2y$ and hence a positive even $x$,
giving cost at least $2m+3>N$. At $N=0$ there are no tested words and zero
scores suffice.

Thus `palette_iff` gives the exact range for **all finite families**. An integer
upper bound $H$ on every entry, candidate included, works universally through
$N$ if and only if $H\ge2\max\{N,2N-3\}$.

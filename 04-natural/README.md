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
The sharp example is the candidate $(1,4)$
against $(0,5)$ and $(4,0)$. It needs $x>y$ and $4y>3x$, so its least winning
counts are $(5,4)$. For the inverse problem, matching all comparisons through cost
five can require scores as high as fourteen.

## Which counts can win first?

Let the integer scores lie in $[0,U]\times[0,V]$. A **first win** is a win of
least cost. The set of possible first wins with both counts positive is exactly

$$
\{(x,y)\in\mathbb{Z}_{>0}^2 : x\le V,\ y\le U,\ \gcd(x,y)=1\}.
$$

The coordinate bounds are reversed. Two rivals already realize every pair, and
adding arbitrarily many rivals cannot enlarge the set. In fact, whenever a first
win uses both probes, **two of the actual rivals certify it**. Every word beating
those two has at least $x$ copies of the first probe and at least $y$ of the second.
In particular the mixed first win is unique.

Here is the argument in [Axis.lean](TetraStereo/Axis.lean). Dividing out a common
factor would reduce the cost. For a coprime mixed pair, the Euclidean algorithm
splits it into two smaller words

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

These inequalities force $x=b+d\le V$ and $y=a+c\le U$. To see why the same
two rivals certify minimality, let $\Delta=r-s_i$. The failure at $(b,a)$ means
$b\Delta_0+a\Delta_1\le 0$. If $(u,v)$ beats rival $i$, then

$$
(au-bv)\Delta_0=a(u\Delta_0+v\Delta_1)-v(b\Delta_0+a\Delta_1)>0.
$$

Since $\Delta_0\ge a>0$, integrality gives $au-bv\ge 1$. The same argument
for rival $j$ gives $dv-cu\ge1$ when $(u,v)$ beats it too. Inverting the determinant-one
matrix gives $u\ge x$ and $v\ge y$. Conversely the candidate $(a,d)$ and rivals
$(0,x)$ and $(y,0)$ meet the bounds. The candidate wins by exactly one against
each at $(x,y)$, and no cheaper win is possible. At the far corner $(V,U)$, the
opposing rows $(0,V)$ and $(U,0)$ are forced and $V r_0+U r_1=UV+1$.

The comparison targets for this argument are `primitive`, `certificate`,
`mixed_bounds`, `least_counts`, `forced_corners`, `axial_model` and `spectrum`.

## Exact stopping rule

The least universal budget is the maximum of 1 and all the costs in the displayed
coprime set (`stable_iff`). The 1 covers axial tests and allows empty rival sets,
even for a score box of zero width. For positive coprime $U,V$ the answer is
$U+V$ (`coprime_box`). For $U=V=H\ge2$ the corner is excluded but $(H,H-1)$
is available, giving $2H-1$ (`square`). For $H=1$ the answer is two.

The bound holds simultaneously over **all** finite tables in the box, every label,
and every rival subset. In a square with $H\ge2$, for a nonempty rival set,
blocking the candidate through cost $2H-1$ is equivalent to some convex combination
of the rival rows dominating the candidate in both coordinates (`finite_domination`).

## Exact score range for a finite budget

Start with real gain rows, one per rival. Each gain is the candidate score minus
that rival's score, coordinate by coordinate. We want integer scores such that
every positive total gain through cost $N$ remains positive and every zero or
negative total becomes strictly negative. Comparisons among rivals are unrestricted.

Put $K=\max\{N,2N-3\}$. The row $(K,K)$ works simultaneously for every comparison,
with all rival scores in $[0,2K]$. The proof in [Palette.lean](TetraStereo/Palette.lean)
uses the order of the frequencies $x/(x+y)$. For a positive first gain and
nonpositive second gain, choose a winning word $(p,q)$ of smallest winning
frequency and a losing or tied word $(s,t)$ of largest nonwinning frequency.
Represent axial directions by unit words. The combined word lies strictly between
those two directions, so the integer gain $(q+t,-p-s)$ gives the required signs.
Each coordinate sum is at most $K$. With an axial word this follows from the unit
normalization. For two mixed words each coordinate is at most $N-1$, and equality
in the same coordinate for both would make the words identical. Swapping probes
handles the reverse orientation. Constant signs and the empty budget are separate
cases.

The bound is necessary even for **two opposite gains with no ties on the tested
words**. For $N\ge3$, put $m=N-2$ and take $(2m+1,-2)$ and its negative. The
words $(1,m)$ and $(1,m+1)$ have opposite signs for each row. In an integer
realization the margins on those words differ by at least two. Consequently
one rival's first score must be at least $2m+1$ below the candidate's and the
other's at least $2m+1$ above. The range must span at least $4N-6$. For $N=1,2$,
use $m=N-1$ and the words $(1,m)$ and $(0,1)$ to force a span of $2N$.
At $N=0$ zero scores suffice. The exact comparison targets are `shared_root`,
`sharp_palette` and `palette_iff`.

## Connection with Paper 4

The fourteen two-probe results are a formal supplement to Sections 10–12. The
five original comparisons in [Natural.lean](TetraStereo/Natural.lean) concern
arbitrary finite probe sets. Theorems `natural` and `realize` give integer scores
for finite budgets and preserve prescribed first wins. Theorems `permanent` and
`domination` identify permanent dependence with convex domination by a nonempty
rival family. Theorem `stabilize` gives a simultaneous threshold for each fixed
finite real score table. The explicit uniform bounds above concern the two-probe
case under the stated hypotheses.

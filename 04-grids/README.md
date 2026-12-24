# Graviterra · Parity transversals and the second optimum in open lattice cones

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 4 on Hexagon](https://hexagonmath.org/2612.06669v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/composition/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/composition.md) · [Registration scope](../README.md#palomar-preflight-and-intake)

How many points must one check to find **every second minimizer** of a linear cost
on the lattice points of an open cone? For the class below, at most $2^d-1$ explicit
reflections suffice, even when the cone contains infinitely many lattice points.

## The class of cones and the finite search

Choose one digit in $\mathbb Z^d$ from each parity class. Write $A$ for this set of
$2^d$ digits. Assume the lattice points in its hull are precisely $A$. Lean defines
the hull on lattice points by all integer linear supporting inequalities.
One source of these sets is an empty lattice polytope with $2^d$ vertices.
This is the extremal vertex count from the elementary parity bound. Two distinct
vertices in the same parity class would have a lattice midpoint distinct from
every vertex.

Let $g_i$ be finitely many integer linear forms. Require $g_i(a)\ge 0$ on $A$
for every $i$, with exactly one digit $q$ satisfying all the inequalities strictly.
Let $W$ be **all** lattice points $x$ with $g_i(x)>0$ for every $i$.
Let $f$ be an integer linear cost with $f(a)<f(q)$ on $A\setminus\{q\}$.
These tests concern the digits alone.

Then $q$ is the unique minimizer of $f$ on $W$. For the next optimum form the list

$$
S=\{2q-a : a\in A,\ a\ne q,\ 2q-a\in W\}.
$$

The minimizers of $f$ on $W\setminus\{q\}$ are **exactly** the minimizers on $S$,
including every tie. If $S$ is empty, $W=\{q\}$. Indeed, every $x\in W$ other than
$q$ admits $y\in S$ with $f(q)<f(y)\le f(x)$, strictly cheaper whenever $y\ne x$
(`reflection`, `second_iff`). Even with ties at the top of the digit set, every
integer linear form maximized there at $q$ is minimized at $q$ on $W$
(`simultaneous`).

## Why descent works

For $x\in\mathbb Z^d$, let $a$ be its unique digit of the same parity. Set
$T(x)=(x+a)/2$. This step preserves every strict inequality defining $W$.
Undoing the step sends $y$ to **$2y-a$**. For an outermost-first word
$w=(a_0,\ldots,a_{m-1})$ let $R_w$ denote the composition of these inverse branches.
The weighted identity is

$$
R_w(y)=2^m y-\sum_{i=0}^{m-1}2^i a_i.
$$

Every orbit stays in a finite coordinate box and so reaches a cycle.
A cycle point $x=R_w(x)$ for a nonempty word is a weighted mean of its digits.
Thus $x$ lies in the hull. By lattice emptiness it is a digit and therefore fixed.
Every lattice point has a unique expansion $R_w(b)$ with terminal digit $b\in A$
once we remove any trailing copies of $b$. Every strict point has $b=q$
(`trapped_lattice`, `cycle_hull`, `unique_code`, `win_code`).

The last nontrivial point on descent from a strict $x\ne q$ has the form $2q-a$
and still wins. Reversing one step doubles the excess over $f(q)$ and adds
$f(q)-f(a)\ge 0$. This proves the search rule and gives a sharp bound for
arbitrary cost windows.

When $S$ is nonempty, put $\delta=\min_{y\in S}(f(y)-f(q))>0$.
If $x\in W$ and $f(x)-f(q)<2^n\delta$, then $T^n(x)=q$ and there is exactly
one length-$n$ word with $R_w(q)=x$, allowing padding by $q$.
Thus enumerating length-$n$ words and filtering by feasibility and cost recovers
the entire window (`window`). The strict threshold is sharp in general.
For $A=\{0,1\}$,
$g=f=\mathrm{id}$, $q=1$ and $\delta=1$, the point $1+2^n$ reaches $2$ after
$n$ steps (`sharp_window`).

## A criterion for lattice emptiness

Drop the emptiness assumption. Let $B$ be a finite set containing all nondigit
lattice points of the hull. The integer coordinate box spanned by $A$, with $A$
removed, suffices. Lattice emptiness is equivalent to the following two conditions
(`empty_iff`, `weighted`).

1. For distinct digits $a,b$, the reflection $2a-b$ lies outside the hull.
2. For every nonconstant word of length $1\le m\le |B|$, the vector
   $\sum_i 2^i a_i$ has at least one coordinate indivisible by $2^m-1$.

The first condition prevents nondigit hull points from reaching a digit.
Their orbits would therefore contain a cycle of length at most $|B|$, violating
the second condition. The first condition holds whenever every digit is exposed
by an integer linear form (`rigid_of_exposed`). Under this condition lattice
emptiness is also equivalent to unique reduced expansions for all lattice points
(`coding_iff`). The abstract Lean results state the two midpoint identities
as `Rule` and use the finite-orbit hypothesis `Trapped` where needed.

## Application to Paper 4

The [formal supplement](TetraStereo/Basins.lean) proves the hypotheses for the
signed cubes $D(J)$ of Paper 4 in dimension $5+|J|$, for every finite $J$.
Here $q$ is row 30 in zero-based numbering with zero tail. For each nonzero
digit $u\ne q$, require $g_u(u)=0$ and $g_u(z)>0$ at every other nonzero digit.
The proof constructs such forms and works for every choice satisfying these tests.
For all nonnegative integer offsets $a,b,c$, the cost is the sum of the count
coordinates of `forward a b c`. The coordinate map is injective and the counts
on the digits are bounded above by those of $q$, so this cost has a strict
maximum there (`cube_rule`, `cube_seed`, `mass_top`).

A second optimum always exists because the zero digit yields the strict
reflection $2q$. In dimension five this reduces the search to 31 candidate
reflections. In all dimensions `cube_optimizer` gives the unique minimizer,
the full second layer and the decoding bound with the actual second gap.

The five [earlier results](TetraStereo/Grids.lean) cover Sections 19 and 26
of the research edition. They include the coordinatewise count bound for strict
wins, the endpoints 14 and 27 of the unshifted fifth coordinate on the 34 rows,
and the stars-and-bars counts with the order of tests forgotten.
The seventeen results in the supplement extend that work. We make no priority claim.

[Independent statements](Challenge.lean) · [Solution imports](Solution.lean) · [Named results](formalization.yaml) · [Verification](verification/README.md)

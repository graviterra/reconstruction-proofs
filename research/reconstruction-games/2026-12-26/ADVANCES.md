# Graviterra · New arguments and corrections from the formal audit

> Historical review for the 25 December dossier. The [current proof map](COVERAGE.md) supersedes its progress statements.

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · 25 December 2026

These arguments supplement [the twelve notes](notes/README.md). They identify improvements over that dossier. [Priority comparisons](LITERATURE.md) are a separate question.

## 1. A prescribed minimum mask is a partial matching

Let $d$ be the degree of an algebraic real $\alpha$. In a finite deterministic recursive game with one live state let $S$ be the set of continuing pairs. Suppose $|S|=d-1$. Then rational terminal rewards realizing $\alpha$ exist **if and only if** both menus meet the minimum size and neither coordinate is repeated in $S$. The minimum size is one for a rational and $\max(3,d)$ for an irrational. The equivalence concerns a prescribed set of entries, so it includes rectangular tables and arbitrary locations of the unused actions. See [the statement and construction](lean/TetraStereo/PaddingRectangle.lean).

The [degree argument](lean/TetraStereo/GameLower.lean) bounds $d$ by one plus the number of rows touched by a continuation. Transposition gives the column bound. At equality, every continuation must contribute a new row and a new column. [Placement](lean/TetraStereo/PaddingPlacement.lean) establishes uniqueness under independent permutations. The extremal games have an everywhere absorbing row and column. [Copying](lean/TetraStereo/PaddingCopies.lean) these actions preserves the count and allows probability mass to be split among the copies.

For irrational $\alpha$, now impose $|w_{ij}-\alpha|<\rho$ on terminal rewards. There is a positive threshold depending only on $\alpha$ below which both menus require at least $d+1$ actions. This follows from a [square selection](lean/TetraStereo/RectangularMinor.lean) inside the active rows or columns, followed by the trace obstruction in [the rectangular proof](lean/TetraStereo/RectangularLower.lean). The [matching construction](lean/TetraStereo/RectangularOptimal.lean) attains $d+1$ and $d-1$ simultaneously, at any positive reward and continuation tolerances. The quadratic case costs three actions in both regimes. At every degree at least three, localization adds one action per player.

## 2. A degree argument at vanishing discounts

The auxiliary matrix for immediate reward $g$, subsequent reward $w$ and absorption matrix $Q$ is
$$
   \delta g + (1-\delta)Q\circ w - v\{\delta J+(1-\delta)Q\}.
$$
Here $J$ is all ones, $g,w,Q$ have rational entries and $Q$ is entrywise nonnegative. Its entries are at most one in the game interpretation. Suppose $\delta_k\downarrow0$ and matrix saddles exist at values $v_k\to\alpha$. The [proof](lean/TetraStereo/DiscountTheorem.lean) even allows nonmonotone sequences of positive normalized discounts.

Pass to germs along a nonprincipal ultrafilter and put $K=\mathbb Q(\delta)$ inside the field of real sequence germs. Complementary slackness makes the equations exact on supported coordinates. Write $A-vD$ for the pencil after zeroing unsupported rows and columns as in [the support restriction](lean/TetraStereo/DiscountBound.lean). The bilinear pairing with the coefficient $D$ of $-v$ is nonzero because at every positive discount it is at least the discount itself. It can be infinitesimal. Replacing it with its ordinary real limit before using this fact would invalidate the argument.

Here is the finite-dimensional step. For $U$ the $K$-span of the entries of $Dy$, suppose the degree of $v$ exceeds $\dim_K U$ or $v$ is transcendental. One can construct a $K$-linear operator $L$ satisfying
$$L(vu)=vL(u)+u\quad(u\in U).$$
The [construction](lean/TetraStereo/GameDegree.lean) recurses on $U\cap v^{-1}U$. A nonzero invariant subspace would already give a polynomial relation of small degree. Applying $L$ to $Ay=vDy$ and multiplying on the left by the other equalizer now forces $x^TDy=0$. This contradicts the pairing. The two descriptions of $D$ by $Q$ and $J-Q$ give the two rank bounds. See [DiscountBound](lean/TetraStereo/DiscountBound.lean) and [DiscountRank](lean/TetraStereo/DiscountRank.lean).

Finally each nonzero coefficient in $K$ factors as a power of $\delta$ times a germ with a nonzero rational limit. Divide by the smallest common order. The terms then have finite limits and at least one limiting coefficient survives. [Specialization](lean/TetraStereo/DiscountOrders.lean) proves that the real limit satisfies a nonzero rational polynomial of no higher degree. This handles rank drops and multiple supported kernels directly.

## 3. A wider reward window and sharp costs for both probability laws

Use the duplicate-action mask of [LAWS](notes/LAWS.md) for an irrational $\alpha$ of degree $m=n+1\ge2$. Take rational rewards with structural zeros at the continuing pairs. Let $H$ bound all absolute centered entries, write $\Delta$ for the four-entry mixed difference and put
$$\tau=-[X^{m-1}]\operatorname{minpoly}_{\mathbb Q}(\alpha)-m\alpha.$$
For positive equalizers, the following sufficient condition forces $\Delta\ne0$ and a one-dimensional kernel.
$$
    (3n-1)H<|\tau|.
$$
The note gives $4n-1$ as the multiplier. To obtain the improvement, suppose $\Delta=0$. The aggregate law is rationally linearly independent. The equation for the duplicate column difference then forces **the two columns to coincide**. Collapse them. For the resulting centered matrix $W$ the [trace formula](lean/TetraStereo/ConstructionTrace.lean) reads
$$
  \tau=(1-n)W_{00}+\sum_{i=1}^{n}(W_{i0}+W_{0i}).
$$
Taking absolute values after collecting the common term gives $n-1+2n=3n-1$. [LawGap](lean/TetraStereo/LawGap.lean) proves the implication. This argument gives a better sufficient condition. It does not prove optimality of the multiplier.

### Why both split rows must grow

Write $F,G$ for the rational vectors in the half-split coordinates of LAWS §5, and $E$ for the Schur complement. Instead of estimating every adjugate coefficient, evaluate the centered pencil at $\alpha+H$. For all sufficiently small $H>0$, the simple real root of the minimal polynomial gives a [lower bound](lean/TetraStereo/ContrastPoly.lean) of $cH$ for the absolute determinant of $E-(\alpha+H)Q$. Normalize the distinguished column of the larger split table by $\Delta$. Its entries are $1$ and $F_i$. Every other entry has absolute value at most $5H$. The [Schur identity](lean/TetraStereo/ContrastBlock.lean) gives the same determinant. The [permutation expansion](lean/TetraStereo/ContrastEstimate.lean) therefore gives
$$
 cH \le (m+1)!\max(1,\|F\|_\infty)(5H)^m .
$$
Transposition gives the same estimate for $G$. Thus both output norms grow at least as $H^{1-m}$. The identity $|\Delta|\,|F_i|\le4H$ gives $0<|\Delta|\le C H^m$. Every common denominator $D$ satisfies $D|\Delta|\ge1$. See [ContrastGrowth](lean/TetraStereo/ContrastGrowth.lean).

### Matching the rates

The qualitative density proof lets the corner tend to zero after the other variables have been chosen. A sharp result requires choosing its order **at the same time** as the rest of the construction. Set the corner to $a^m$. The key fact is that the erased row in the staircase construction becomes continuous at $a=0$ after multiplication by $a^{m-2}$. [ScaleFrame](lean/TetraStereo/ScaleFrame.lean) proves this from the powers of the scaled matrix and the identity defining its initial vector.

[ScaleErase](lean/TetraStereo/ScaleErase.lean) cancels the singular term so each physical reward error equals $a$ times a continuous expression. [ScaleModel](lean/TetraStereo/ScaleModel.lean) bounds these expressions in a common neighborhood. [ScaleRational](lean/TetraStereo/ScaleRational.lean) passes to rational data preserving the strict lower bound $\Delta>a^m/2$. [ScaleWitness](lean/TetraStereo/ScaleWitness.lean) gives the following quantifiers. For every fixed pair of strictly positive laws and every fixed positive law tolerance, there are $c,C>0$ such that for **all sufficiently small** $\rho>0$ there is a rational table attaining
$$
 H<\rho,\qquad \Delta>c\rho^m,\qquad
 \max(\|F\|_\infty,\|G\|_\infty)\,\rho^{m-1}\le C.
$$
The matching necessity estimates above apply to the same tables. In particular $H$ is bounded below by a positive multiple of $\rho$. Density alone does not bound the denominators chosen by this argument. The precision upper bound in LAWS §7 remains separate.

## 4. The integer-image lemma and the critical layer

For an arbitrary rectangular matrix $A$ over $\mathbb Q(r)$ of field degree $d$, the [finite description](lean/TetraStereo/LimitRelations.lean) and [uniform approximation](lean/TetraStereo/LimitUniform.lean) hold even for deficient rank. Independent columns provide coordinates. In those coordinates finitely many integral tests suffice because the subgroup of exact integer relations is a finitely generated $\mathbb Z$-module. The approximation proof uses [projection and transference](lean/TetraStereo/LimitTransference.lean), [quantitative approximation](lean/TetraStereo/LimitKronecker.lean) and [a determinant bound](lean/TetraStereo/LimitArithmetic.lean). See the [comparison with Maksimova and related work](LITERATURE.md#thresholds-and-arithmetic).

The estimates concern **signed** integer corrections of size $O(\eta^{1-d})$ on bounded portions of the closure. They do not justify adding those corrections to nonnegative count vectors whose entries may be too small. This distinction matters for [THREE-LIMIT](notes/THREE-LIMIT.md).

Take finite binary gain and loss supports, disjoint in each column, with $M$ rivals. Suppose $0<r<\infty$, strict feasibility holds for every $0\le t<r$ and fails at $r$. The charged-round procedure terminates with a count $h\ge1$ satisfying
$$
 h\max\{1+\max(r,1/r),[\mathbb Q(r):\mathbb Q]\}\le M.
$$
Each charged layer inherits its own degree obstruction. See [ClosureRounds](lean/TetraStereo/ClosureRounds.lean). The inequality alone gives no general theorem equating $h$ with the cost exponent. The [rational endpoint result](Endpoint-review.md) and [infinite-threshold theorem](lean/TetraStereo/Depth-review.md) concern distinct regimes.

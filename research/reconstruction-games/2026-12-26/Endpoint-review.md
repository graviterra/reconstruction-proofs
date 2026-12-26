# Graviterra · The rational endpoint of the critical cost law

> Historical review for the 25 December dossier. The [current proof map](COVERAGE.md) supersedes its progress statements.

25 December 2026 · Formalization of [GAMES §5](notes/GAMES.md) and the rational endpoint in [THREE-LIMIT §6](notes/THREE-LIMIT.md)

**The coefficient $1+r$ occurs at a positive threshold $r$ exactly when $r$ is rational.** A finite closure with every other label as a rival suffices. For the explicit closure below, the integer optimum has an exact formula near the threshold. The bounded error reaches every value in a half-open interval arbitrarily close to the threshold.

The Lean declarations are in `Graviterra.Endpoint`. The entry points are [rational_iff](lean/TetraStereo/EndpointClassification.lean#L79) and [rational_construction](lean/TetraStereo/EndpointClassification.lean#L55).

## Meaning of the coefficient

Write $W(t)$ for the least budget guaranteeing unit margin at loss $t$ against the designated rivals in every admissible realization. The letters and their integer repetition counts can depend on the realization. The cap is $1+t$. A positive gain against a designated rival must be at least one. A threshold $r>0$ means some finite budget succeeds for each $0\le t<r$, and no budget succeeds at or above $r$.

[Sharp](lean/TetraStereo/EndpointClassification.lean#L14) states the threshold condition, identifies every feasible budget near the threshold and gives the limit $\delta W(r-\delta)\to1+r$ as $\delta\downarrow0$. Lean indexes the cost function by the distance $\delta$ to the threshold. Its values far from zero need not be optimal. The conclusion concerns the least integer budget.

## Exact construction

Take $r=p/q$ with positive coprime integers $p,q$, and put $b=p+q$. Use one target and $b$ rivals. In the [cyclic table](lean/TetraStereo/EndpointTable.lean) a pair $i,j$ wins when $(i+j)\bmod b<p$ and loses otherwise. Every pair terminates. Each column has $p$ wins and $q$ losses, and the same holds for rows.

Two gain sets of equal finite size can be nested only when equal. Since losses are exactly the complements of the gains, this supplies both compatibility conditions in [no_markers](lean/TetraStereo/ClosureMenu.lean). The resulting closure has exactly the same feasible budgets as the table for every nonnegative loss. The common row and column score sum is $p-tq$. Uniform repetitions give feasibility below $r$, and summing the row constraints rules it out at and above $r$.

For $0<\delta\le r$ with $qb\delta\le1$, [exact_cost](lean/TetraStereo/EndpointExact.lean#L103) gives

$$
W(r-\delta)=b\left\lceil\frac{1}{q\delta}\right\rceil.
$$

Here is why no uneven distribution of repetitions improves the answer.

1. Taking $\lceil1/(q\delta)\rceil$ copies of each column gives margin at least one in each row.
2. Suppose a shorter feasible word has length $n$. Across all rows it records $pn$ wins. Pick a row with $a$ wins and $ba\le pn$. Set $t=r-\delta$. The score on that row is $(1+t)a-tn\ge1$. The following identity separates its score from the integer deficit.

$$
q\delta n=b\big((1+t)a-tn\big)+(1+t)(pn-ba).
$$

3. The proposed improvement would give $q\delta n<b+qb\delta\le b+1$. Since $t\ge0$, any positive integer deficit would force $q\delta n\ge b+1$. Hence $pn=ba$.
4. Coprimality gives $b\mid n$. Writing $n=bm$, the same identity gives $q\delta m\ge1$. This contradicts the proposed improvement.

The smallness condition is sufficient. Extending the formula to all $0<\delta\le r$ would be false. For $p=2,q=1,\delta=2$, any two distinct columns cover all three rivals at zero loss, and one column misses a rival. The optimum is two while the uniform formula gives three.

## Sharp error

Let $E(\delta)=W(r-\delta)-(1+r)/\delta$. In the stated window $0\le E(\delta)<b$. With $0<u\le1$ and $\delta=1/(q(n+u))$, the error equals $b(1-u)$ for all sufficiently large integers $n$. In particular the half step gives $b/2$. [recurrent](lean/TetraStereo/EndpointOscillation.lean#L47) and [endpoint_error](lean/TetraStereo/EndpointClassification.lean#L27) establish the full range of recurrent values and

$$
\liminf_{\delta\downarrow0}|E(\delta)|=0,\qquad
\limsup_{\delta\downarrow0}|E(\delta)|=b.
$$

Thus at degree one and order one the $O(1)$ error in the dossier cannot be replaced uniformly by $o(1)$, even with $r$ fixed and the coefficient prescribed to be $1+r$.

## Necessity and the irrational gap

[EndpointNecessity](lean/TetraStereo/EndpointNecessity.lean) allows any finite normalized closure and any designated rival set. Suppose no budget works at $r>0$. This forces the rival set to be nonempty. The closure's columns indexed by maximal closed sets omitting the target give a game whose scores coincide with the original gains, ties and losses. [robust_iff](lean/TetraStereo/ClosurePencil.lean#L212) transfers budgets, and [integral_positive](lean/TetraStereo/ClosureThreshold.lean#L48) converts a hypothetical strictly positive real output at $r$ to an integer win. Hence the game satisfies the obstruction needed by [Game.endpoint](lean/TetraStereo/GameCost.lean#L101).

* `closure_lower` gives $\delta k\ge1+r$ for every feasible budget $k$ at loss $r-\delta$ with $0<\delta\le r$.
* `rational_sequence` forces rationality whenever even one sequence of feasible budgets approaches the scaled endpoint as $\delta\to0$. Optimality of those budgets is unnecessary.
* `strict_gap` gives a single $\epsilon>0$ for the fixed closure, target, rival set and irrational obstruction. Every feasible budget for $0<\delta\le\min(\epsilon,r)$ satisfies $\delta k\ge1+r+\epsilon$. The proof does not require existence of a leading coefficient. The implication can be vacuous if no nearby budgets work. At a genuine threshold nearby budgets do exist.

## Checks and scope

The five modules compiled in the isolated bounded project with the 6 GiB aggregate limit and zero swap. The last selected dependency plan contained 40 local modules including these five. The combined project receipt determines replay status. This development used the original integer budget definition throughout.

An additional finite check enumerated all count vectors of total length up to $b(b+1)$ for each reduced split with $2\le b\le5$. For each length it maximized the smallest row win count. At phases $u=0,1/4,1/2,3/4,1$ with $n=b$, the resulting 45 integer minima all matched the formula. The enumeration covered 1,320,718 count vectors. It is a separate sanity check.

This establishes the boundary coefficient and its sharp error in the simple rational case. Interior coefficients, higher orders and the general asymptotic expansion for arbitrary fixed closures remain separate parts of the dossier.

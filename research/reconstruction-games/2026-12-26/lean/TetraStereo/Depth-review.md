# Graviterra · Infinite threshold and degree of the integer budget

> Preserved review from the previous audit. See the [expanded proof map](../../COVERAGE.md) for current results.

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

This supplement updates the ONE §2 boundary of [Closure-review.md](Closure-review.md). All three additional modules passed bounded Lean elaboration. Independent kernel replay is recorded separately.

* [DepthProfile.lean](DepthProfile.lean) defines the simultaneous deletion algorithm, proves exhaustion or a nonempty stable obstruction, and gives explicit formulas for the profile bounds. The natural number l is the loss parameter. The cap M equals l+1. The profile p lists the nonempty layer sizes, D is its length and m is its sum. Theorem `cap_product` gives the product formula after multiplying the upper budget by l and adding one. Theorem `cap_global` bounds it by the geometric sum for positive l.
* [DepthBounds.lean](DepthBounds.lean), `bounds`, proves both universal finite inequalities of equation (2) for every finite signed menu with disjoint gains and losses and an exhausting profile. The lower bound is a feasibility certificate. For every winning budget T there is an allowed initial suffix count at most T. At each step, T, Y and Z are consecutive suffix totals. The local constraints are Y ≤ T, Y ≤ Z + mⱼ u and 1 + M u ≤ T for a natural u. Existence of u is precisely the ceiling condition since mⱼ is positive. The empty tail condition sets the final outgoing suffix to zero. In the proof u counts the losses suffered by the worst row in the current layer. The upper construction covers each currently removable row while never harming the residual rows.
* [DepthClosure.lean](DepthClosure.lean) transfers the budget equivalence to all finite normalized closures with the ONE unit-gap and unit-margin assumptions. Theorem `release_profile` characterizes finite guaranteed budgets at every integer parameter. Theorem `degree` gives the exact growth order for nonempty rival sets. Every guaranteed budget T satisfies M^(D−1) ≤ m^(D−1) T and the budget (m+1)^D M^(D−1) always suffices. Thus the exponent is D−1 without any appeal to eventual quasipolynomiality.

The two extremal constructions attaining the profile inequalities, exact leading coefficient, period statements and the assertion of eventual quasipolynomiality remain outside these files. Earlier sources and the attribution of Shen's theorem are discussed in [Closure-review.md](Closure-review.md). This supplement makes no additional priority claim.

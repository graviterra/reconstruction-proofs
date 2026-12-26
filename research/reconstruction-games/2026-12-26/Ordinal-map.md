# Graviterra · Isolation prices and release at an infinite threshold

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

## [TWO](notes/TWO.md) · Isolating a prescribed ray

The namespace is `Graviterra.Isolation`. Write $d=m-1$, $k=q-1$ and $B$ for the budget. The target has zero gap in `ext`. Injectivity of this extension expresses strict individual orders. The cost estimates use the largest absolute gap $H$. [`bounded.scores`](lean/TetraStereo/SpectralTwoSpectrum.lean) gives scores of range at most $2H$.

| Part | Lean entry points | Conclusion |
| --- | --- | --- |
| §1 | [`Framing.game`, `reweight`, `single`](lean/TetraStereo/FramingGame.lean) | [`EqTest`](lean/TetraStereo/IsolationBalance.lean) is equivalent to full-support mutual best responses at value zero with the prescribed column law. Positive counts may change. A winning outside letter precludes isolation. |
| §§2–3, Theorem A | [`price_scaled`](lean/TetraStereo/SpectralTwoSpectrum.lean), [`strict_power_gap`](lean/TetraStereo/IsolationPacking.lean), [`ordinal_gap`](lean/TetraStereo/LinearSimplex.lean) | Explicit inequalities give $B^d\le C H^k$ and $B<C'H$. Failure of equilibrium strengthens the first exponent to $d+1$. These bounds allow ties on composite words. |
| §4, Theorem A | [`Framing.int_exists`](lean/TetraStereo/FramingLimit.lean), [`coarse`](lean/TetraStereo/FramingCoarse.lean), [`upper`, `external`](lean/TetraStereo/FramingUpper.lean) | For $0<k\le d$ and a passing test, all budgets covering the word admit strict composite orders with support gaps satisfying $\lvert g\rvert^k\le K B^d$. Outside gaps are linear if each outside probe has a rival above the target. |
| §4, insertion and tests | [`Framing.labels`](lean/TetraStereo/FramingLabels.lean), [`Prefixes.test`](lean/TetraStereo/FramingFixed.lean), [`Flow.strong`, `two_iff`](lean/TetraStereo/FramingOrdinal.lean) | Extra labels preserve designated comparisons. Fixed left weights give a linear test on all pairs of normalized prefixes. Strong connectivity suffices. Two rivals have the exact two-sided criterion for budgets at least one larger than the word. |
| §4, exponents | [`rational_exponents`](lean/TetraStereo/SpectralTwoSpectrum.lean), [`Framing.Examples`](lean/TetraStereo/FramingExamples.lean) | Every rational exponent at least one occurs. The examples check the cyclic and alternating orders and the cover with one outside letter. |
| §5, Theorem B | [`linear_criterion`](lean/TetraStereo/LinearLimit.lean), [`only_normal`](lean/TetraStereo/LinearSimplex.lean) | The cone and singleton-simplex tests agree. Linear price on an unbounded sequence implies the full linear bound for strict individual orders. |
| §6, Theorem C | [`cover_support`, `cover_external`](lean/TetraStereo/SpectralTwoOutside.lean), [`quadratic_witness`](lean/TetraStereo/SpectralTwoSharp.lean), [`Framing.selected`, `private_linear`](lean/TetraStereo/FramingLinear.lean) | Irredundant covers have linear support cost and quadratic total cost in general. Total cost is linear when the selected private rivals cover all outside probes. |
| §6, extra rival | [`Framing.support`, `escalate`](lean/TetraStereo/FramingEscalate.lean), [`increase`](lean/TetraStereo/FramingIncrease.lean) | A last rival who alone wins the outside letter forces $B^{d+k}\le C \lvert z\rvert^k$ for its outside gap $z$. The matching construction keeps composite orders strict. With two original rivals the support and total exponents are $m-1$ and $m$. |

The §4 construction rounds a square completion to [odd determinant](lean/TetraStereo/FramingRound.lean) and uses [integer carries](lean/TetraStereo/SpectralTwoCarry.lean) for compression. [`Framing.congruence`](lean/TetraStereo/FramingCongruence.lean) separately checks the signed-digit kernel in equation (6) for pairwise coprime moduli with sufficiently large product.

## [ONE](notes/ONE.md) · Infinite threshold

The base namespace is `Graviterra.Capped`. Except for `Digits` and §1, the names below are under `Depth`. The profile $p$ lists the successive nonempty deletion sizes. Write $D$ for its length and $M=1+\lambda$.

| Part | Lean entry points | Conclusion |
| --- | --- | --- |
| §1 | [`robust_iff`, `attained`, `integral_iff`](lean/TetraStereo/ClosurePencil.lean), [`menu_exact`, `menu_enlarged`](lean/TetraStereo/ClosureMenu.lean) | The copoint program gives the worst budget for each required margin. The extremal table is integral at integral caps. The menu identifies the copoints and their enlargements. |
| §2 | [`stuck`, `bounds`](lean/TetraStereo/DepthBounds.lean), [`cap_product`, `cap_global`](lean/TetraStereo/DepthProfile.lean), [`all_real`, `ceiling`, `singletons`](lean/TetraStereo/InfiniteLayers.lean) | Release for every nonnegative real parameter is equivalent to a unique exhausting profile. The recursive suffix totals encode the exact ceiling constraints. Singleton layers attain the geometric sum. |
| Theorem 2 | [`PolesLift.upper_sharp`, `lower_sharp`](lean/TetraStereo/InfiniteActual.lean), [`Balance.criterion`](lean/TetraStereo/InfiniteBalance.lean) | For each nonempty positive list, a closure on the target and rivals attains the product bound. A closure allowing markers attains the lower program. Each closure has the prescribed copoint profile. Balanced profiles exactly maximize the upper bound at fixed size and depth for positive integer loss. |
| Theorem 3 | [`Digits.horizon`](lean/TetraStereo/DigitsTheorem.lean), [`Mixed.leading`, `safe_eventual`](lean/TetraStereo/InfiniteMixed.lean) | All eventual residue polynomials have degree $D-1$ with a common positive rational leading coefficient. The real limit equals the mixed program minimum. At depth one the safe-cover cost is eventually exact. |
| §3, proportions | [`Mixed.compact`, `accumulation`](lean/TetraStereo/InfiniteLower.lean), [`recovery`](lean/TetraStereo/InfiniteRecovery.lean) | Optimal sequences have convergent scaled subsequences. Each limit solves the program. Every feasible scaled vector is recovered by integer words with its predicted limiting cost. |
| §3, endpoints | [`Mixed.endpoints`](lean/TetraStereo/InfiniteExtremes.lean), [`PolesLift.lower`, `upper`](lean/TetraStereo/InfiniteWitness.lean) | At depth at least two the extremes are the reciprocal product of the first $D-2$ sizes and the product of all sizes. Actual closures realize both. |
| Theorem 4 | [`PolesLift.spectrum`](lean/TetraStereo/InfiniteSpectrumAll.lean), [`explicit`](lean/TetraStereo/InfiniteActual.lean), [`Period.least`](lean/TetraStereo/InfinitePeriod.lean) | Using only the target and rivals gives exactly the positive integers at depth one, rationals at least one at depth two and all positive rationals thereafter. Equation (4) holds for $M\ge q$ in the construction. A reduced denominator $q$ is the least eventual period, even allowing real constituent polynomials. |

[`PolesLift.realized`, `native` and `auxiliary`](lean/TetraStereo/InfinitePoles.lean) transfer the deletion sequence itself. Every menu column has a copoint representative, and every actual copoint comes from the menu. [`relay`](lean/TetraStereo/InfiniteProfile.lean) identifies each remainder and front under the rival embedding. The separate [`PolesLift.price`](lean/TetraStereo/InfiniteWitness.lean) transfers the least budget for every nonnegative real parameter.

The [grade convention](lean/TetraStereo/InfiniteGrade.lean) numbers a column of level $j$ by $D-j$. Grade zero is forced to vanish in the limit, grade one is integral and grade $D$ supplies the objective. See the [threshold map](Threshold-map.md) for finite thresholds.

## Deletion estimates and the four-probe test

* [AxisGram](lean/TetraStereo/AxisGram.lean) diagonalizes the Gram matrix of the normalized deletion. [AxisBounds](lean/TetraStereo/AxisBounds.lean) packs by coordinate bins after the rotation. [AxisDeletion](lean/TetraStereo/AxisDeletion.lean) proves separation and the spectral product bound for every deletion, encoded by a permutation of the rivals and omission of position `none`.
* [AxisMargins](lean/TetraStereo/AxisMargins.lean) gives finite bounds. For a positive integer $R$ with $R(|x|+d)\le B$, assume $H^k\le C(R+1)^d$. Every winning margin stays bounded independently of $B$. For each deletion and each singular value $s$, one has $H\le L(1+s)$ with $L$ depending only on $C,d,k$. Thus $s\ge H/(2L)$ once $H\ge 2L$.
* [FourCount](lean/TetraStereo/FourCount.lean), [FourTable](lean/TetraStereo/FourTable.lean) and [FourCheck](lean/TetraStereo/FourCheck.lean) prove the example at budget 100. The bijection with `Fin 25` proves exactly the 25 nonempty multiples win. The proof counts 4,598,125 unordered words with repetitions and rules out all ties.
* [IsolationPacking](lean/TetraStereo/IsolationPacking.lean) uses an extra discrete digit. Its failure bound $B^{d+1}\le (|x|+d)^{d+1}F(x)^k H^k$ holds without the restriction $k\le d$. The construction attaining exponent $d/k$ in the passing case retains $0<k\le d$.

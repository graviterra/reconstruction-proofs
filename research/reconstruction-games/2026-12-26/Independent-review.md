# Graviterra independent review of the twelve-note formalization

> Historical review for the 25 December dossier. The [current proof map](COVERAGE.md) supersedes its progress statements.

25 December 2026 · Independent AI source review

**The joint minima hold in the formal model.** I found no circular assumption of equalizers, full support or algebraicity in the lower bound. The main risk in reporting the result is extending its game model or its value definition. The other substantial risk is treating an intermediate replay as evidence for a moving source tree.

## Scope and method

I traced [deterministic_values](lean/TetraStereo/GameUniform.lean#L90), [LowerBounds and both_minima](lean/TetraStereo/GameClassification.lean#L23), the law tests, binary constructions, full-degree extremizers and the endpoint cost argument. I compared theorem statements and selected proof steps with the [original dossier](notes/README.md) across all twelve notes. I also did independent exact arithmetic checks and inspected the verification scripts and saved receipts. The evidence baseline is the [96-module stage plan](evidence/stage/plan). I describe selected newer sources separately. Later additions need their own receipt.

This is an internal second reading by a separate AI reviewer. It includes no new Lean build or kernel run, outside expert certification, priority assessment or exhaustive review of every written proof.

## Findings

These observations concern the historical scripts with SHA-256 prefixes `7140303c` for `test` and `f72174a9` for `replay`. A successor can address them without rewriting any saved evidence.

### [MEDIUM] Replay coverage can be overstated by the wrapper

In `tmp/graviterra-twelve/replay` lines 13–18, the checker receives the prefix `TetraStereo`. The shell prints uppercase `REPLAYED` lines from the plan after a successful exit. Thus a missing module can still get a success line if the checker handles the other modules. The reported list alone cannot certify coverage.

Compare the sorted multiset of LeanChecker's own lowercase `replaying` lines with the plan and the expected project objects. Fail on a mismatch. I made that comparison independently for all three saved receipts and found no mismatch.

### [MEDIUM] The early manifests cover only part of the checker input

In `tmp/graviterra-twelve/replay` lines 19–21 the hashes cover bare `.olean` files after replay. Lean 4.37.1 `LeanChecker.lean` lines 17–35 also read the available `.olean.server` and `.olean.private` parts. Both are present in these builds. In addition, `tmp/graviterra-twelve/test` copies only named sources into a reusable project. Its copied dependencies can be older than the export. Matching a plan proves the selected names agree, while changes to contents can preserve the same names.

Freeze the selected source tree, reconcile local import closure, and hash all project object parts before and after replay. Preserve older manifests with their matching snapshots. During this review the stage copy of `ClosureSchedule.lean` matched its recorded hash beginning `29079857`. The export had advanced to `1307adcf` with the new `Window` argument. This is ordinary development drift. The old receipt cannot certify that revision.

### [LOW] The comment above StrongValue can mislead about quantifier order

[GameValues lines 71–85](lean/TetraStereo/GameValues.lean#L71) put the strategy and geometric bound `q` before the adversary. The two existential convergence thresholds inside `Guarantees` follow the adversary. The stronger conclusion is sound because `Control.uniform` and `Control.discount` give explicit bounds independent of the response. `StrongValue.uniform` also collects the common horizon explicitly. Clarify the comment by saying that the common geometric bound supplies both uniform rates.

## Deterministic games and the exact minima

[GamePlay](lean/TetraStereo/GamePlay.lean) encodes one live state. A pure pair repeats with zero reward or immediately pays a rational amount that then persists. The reward field on repeating pairs is ignored. Behavioral strategies map observed action histories to distributions. `joint` takes the product conditional on each history. This encodes independent simultaneous randomization. A pure looping pair can repeat forever.

[GameLimit](lean/TetraStereo/GameLimit.lean#L48) uses a normalized discount parameter δ. After subtracting the proposed value v, the Bellman entry is w − v on absorption and −δv on continuation. These are precisely the inequalities obtained by subtracting δv from `gap ((1−δ)v)`. Three distinct assertions matter here.

* `Limit α` needs one sequence of positive discounts at most one tending to zero, with saddle values converging to α. This weak hypothesis suffices for necessity. It does not postulate convergence for all games.
* `Discounted α` supplies existence and uniqueness of the scalar saddle value at every such discount and a common linear error bound. Cross-play in `saddle_order` makes the scalar unique. The mixtures may vary with δ.
* `Uniform α` supplies stationary fully supported strategies with a common horizon valid for every behavioral opponent and every starting history. Under `Control`, survival after n stages is at most qⁿ and expected stage reward is α times the probability of absorption by that stage. The errors for the average and normalized discounted series are at most |α| divided by n(1−q) and δ|α| divided by 1−q respectively. The result concerns the play of either forcing strategy against arbitrary responses.

**Two interpretation steps outside the stage statements.** To connect a fixed-discount Bellman saddle to exact security in the infinite discounted series, assign v to the live frontier after n rounds and the terminal reward to absorbed states. Induct backwards using the two saddle inequalities against arbitrary conditional responses. Replacing this frontier by actual future payoffs changes the result by at most (1−δ)ⁿ times the sum of |v| and the largest absolute reward. The error vanishes.

To start from the usual uniform value with possibly ε-dependent strategies, bound all rewards in absolute value by M. On nonempty action sets, [saddle](lean/TetraStereo/GameSaddle.lean#L26) with endpoints −M and M gives a Bellman saddle for each positive discount up to one. For any pair of strategies with expected n-stage average Aₙ, the normalized discounted payoff is

$$
\sum_{n\ge1} n\delta^2(1-\delta)^{n-1} A_n .
$$

This follows by summing the geometric tail for each stage. The weights sum to one and the mass of every fixed initial segment goes to zero. Hence each player's uniform ε-guarantee passes to small discounts up to a vanishing error. Together these arguments give convergence of the scalar saddle values and thus the hypothesis of `LowerBounds`. This is a written bridge for the broader interpretation.

**Why necessity has content.** [GameExtract](lean/TetraStereo/GameExtract.lean) obtains a nonempty subgame from a nonzero limit. For a positive limit it keeps rows touching absorption on the limiting column support, normalizes the retained mass, then removes untouched columns. Strict positivity of the discounted target eventually prevents zero retained mass. Tightness on the positive supports gives both equalities. Transposition and negation handle negative limits. At zero the all-loop one-action game has a zero saddle limit and lacks equalizers. `algebraic_limit` handles zero directly. Empty action types could trivialize the bare equalizer equations, but a normalized `Mix` cannot inhabit an empty type and `Core` requires both restricted types to be inhabited.

[GameDegree](lean/TetraStereo/GameDegree.lean) gives a rational linear map satisfying the derivative identity on a specified finite-dimensional subspace under the contrary degree hypothesis. [pencil_degree](lean/TetraStereo/GameNecessity.lean#L31) applies it to the right equation and cancels the derivative terms using the left equation, contradicting the nonzero pairing. This avoids assuming a global derivation. In [live_bound](lean/TetraStereo/GameLower.lean#L18) all rows without a loop give the same sum of the column weights. Each remaining row contributes at most one further generator and injects into the original loop pairs. With two rows a column containing a loop has only one possible absorbing entry. Its rational reward would have to equal the irrational target. The transpose gives the other side.

| Degree d | Actions on each side | Repeating pairs | Witness |
| --- | --- | --- | --- |
| 1 | 1 | 0 | Immediate rational reward |
| 2 | 3 | 1 | [quadratic_game](lean/TetraStereo/GameQuadratic.lean#L73) |
| At least 3 | d | d−1 | [minimal_game](lean/TetraStereo/GameOptimal.lean#L45) with loops at every diagonal position except index zero |

These are simultaneous minima. The irrational lower bound covers rectangular tables, and square witnesses suffice to attain both bounds. The quadratic branch of `minimal_game` on its own has two loops. The one-loop construction in `both_minima` is essential. Its supporting theorem `quadratic_game` also permits arbitrarily small reward windows. The separate continuation bound in `minimal_game` applies to that theorem's own mask.

[SMALL](notes/SMALL.md) §8 also allows stochastic transitions and nonzero rewards during live play. The formal `Game` has neither parameter. The stated minima alone do not certify those wider rank bounds, arbitrary padding, the other d+1 all-diagonal construction, or polynomial bit complexity. For [MASKS](notes/MASKS.md), `fixed_size_rate` concerns the specified diagonal pattern and rapid equalizers. The later `threshold_upper` uses an extra off-diagonal loop at degrees at least four and a bounded reward window independent of the requested speed. For all binary masks at degree three, [cubic_lower](lean/TetraStereo/ConstructionCubic.lean#L176) recovers the inverse-speed lower bound under the stated rapid-play and legality assumptions. In general [full_degree_lower](lean/TetraStereo/ConstructionMask.lean#L53) gives a positive constant with a nonzero pencil pairing.

**Preservation of roots.** [rational_frame](lean/TetraStereo/Construction.lean#L198) returns both an invertible frame F and the exact identity S F = F C after scalar extension. Thus the restored operator is similar to the whole companion, even though the input perturbation uses density. [full_charpoly](lean/TetraStereo/ConstructionTrace.lean#L12) also recovers the minimal polynomial from an eigenvalue of full degree. An arbitrary padded matrix specified only by two equalizer equations would lack this latter implication.

## Prescribed laws and a check with √2

[LawExact](lean/TetraStereo/LawExact.lean#L62) proves the characterization in aggregate and difference coordinates. [LawPhysical](lean/TetraStereo/LawPhysical.lean) and [LawRecognition](lean/TetraStereo/LawRecognition.lean#L43) are later sources. The duplicate actions are `none` and `some a`. Probability vectors use the sum and half-difference. The dual operation on rewards uses the half-sum and full difference. Thus the corner in `mixed_difference` is exactly Δ in [LAWS](notes/LAWS.md), with no extra factor of two.

The two `whole` equations and a normalized positive y give a nonzero right kernel vector. `Single` says all such vectors lie on its line, so nullity really is one. `FieldLaw` asks for a rational basis of the field from the aggregate coordinates, plus membership of the split coordinate. `Tests` includes the nonzero corner, both coarse equations, both split equations and all loop zeros. Linear independence fixes E, F and G. A nonzero product at a constrained diagonal fixes the corner. The arithmetic exclusion of rational coordinates concerns aggregate probabilities.

`recognition` tests a supplied rational table D. Its right side retains the equation `transform a D = assemble E F G l`. The later [LawExistence](lean/TetraStereo/LawExistence.lean) closes the quantifier gap in [LAWS §5](notes/LAWS.md). The inverse of the reward operation takes its aggregate and difference inputs to the aggregate plus or minus half the difference. `transform_onto` applies that inverse on both axes over the rationals. Thus `existence` removes D from the test side. The additional `parameter_unique` has the required nonzero product hypothesis.

The later [dense_law](lean/TetraStereo/ConstructionDense.lean) chooses rational data in any open neighborhood in transformed coordinates. [point_support](lean/TetraStereo/ConstructionPhysical.lean) transfers the equations and both kernel lines to the physical table for positive lifted vectors. The [prescribed statement](lean/TetraStereo/ConstructionPrescribed.lean) asks for simultaneous approximation of the two normalized physical vectors, an independently chosen reward window and strictly positive mixed difference. Those conditions alone give neither an automatic nullity theorem for every small-window table nor a quantitative contrast bound or a bit estimate. Full-degree uniqueness for d actions cannot be invoked directly at d+1 actions.

For an exact check take α = √2, t = α−1, u = t/2. In physical order +, −, ordinary use the matrix and laws

$$
B=\begin{pmatrix}5/2&1/2&-1\\1/2&5/2&3\\2&0&0\end{pmatrix},
\qquad X=\frac{(1-u,1+u,2u)}{1+\alpha},
\qquad Y=\frac{(1+t,1-t,2u)}{1+\alpha}.
$$

Only the bottom right repeats. I checked positivity, both sums, both centered equations and rank two exactly. In aggregate, ordinary, difference order the transformed matrix is

$$
\begin{pmatrix}3/2&1&0\\1&0&2\\0&-4&4\end{pmatrix}.
$$

The Schur data have E diagonal 3/2 and 2, both off-diagonals 1, F = (0,1/2), G = (0,−1), and corner 4. The loop test gives 2 + 4(1/2)(−1) = 0.

This also tests a tempting stronger claim. At δ = 1 the row law X earns (√2,√2,4−2√2) against the three pure columns. The law (2/5,3/5,0) earns (13/10,17/10,7/5) and has a strictly higher minimum. A limiting equalizer need not be optimal at every positive discount.

## Binary rewards and the cost endpoint

[BinaryRealized](lean/TetraStereo/GameBinaryValues.lean) covers every real algebraic target in the closed unit interval with the game guarantees above. In [GameWords](lean/TetraStereo/GameWords.lean), P counts wins and N counts **all absorbing symbols**. Losses number N−P. The use of addition in the cyclic index is equivalent to subtraction after reversing column clone indices.

The stronger [GAMES](notes/GAMES.md) conclusion requires additional construction. For example, a single block with D = 1, Q = 2, scale 1 and length 3 satisfies the integer block constraints. Its cyclic rows are `+−*`, `−*+`, `*+−`. Uniform laws equalize at 1/2. Columns one and two never show the ordered pair (−,+). Thus the count conditions alone do not give two-way separation. A proof of the stronger existence theorem still needs control of separation, extra kernel directions, near-uniformity, field generation and the requested continuation bound.

For [BINARY](notes/BINARY.md) the order is m = n+1. [binary_extremal](lean/TetraStereo/SpectralLimit.lean#L68) assumes `Limit` and degree m on both sides. This forces the extracted subgame to use every action. [both_endpoints and uniform_unique](lean/TetraStereo/SpectralUniform.lean#L66) give witnesses and behavioral uniqueness on all feasible live histories. The weaker stage-limit security test has actual convergent deviation witnesses. For interpretation, even an arbitrary strategy pair has convergent expected stage rewards here. The absolute change between successive stages is bounded by the largest absolute terminal reward times the drop in survival, and the drops telescope. This last argument is a mathematical observation outside the definition of the security test. Reversing both index orders maps the Lean path to the displayed path. Independent relabelings in a game differ from simultaneous relabeling of a matrix in [SPECTRAL](notes/SPECTRAL.md). [extremal](lean/TetraStereo/SpectralExtremal.lean#L70) requires characteristic irreducibility over the rationals. The full path wins at odd order or with a required diagonal of ones. Otherwise the shortened path with one deleted diagonal wins. [Endpoint.pisot](lean/TetraStereo/SpectralMatrix.lean#L77) does include integrality over the integers.

In [GameCost](lean/TetraStereo/GameCost.lean), counts run over columns. `cut` excludes a strictly positive output at the threshold. An all-loop table satisfies this condition with no feasible words. `sharp_cost` and `endpoint` require actual feasible counts. They prove the lower bound and rationality if the endpoint is reached asymptotically. For r = 1 with diagonal wins and off-diagonal losses in a 2 × 2 table, δ = 1/n gives cost exactly 2n by adding the two inequalities and taking counts (n,n). I also verified the minima by finite enumeration for n from 1 through 8.

## Remaining note boundaries

| Note | Scope of the results I checked |
| --- | --- |
| [ONE](notes/ONE.md) | `robust_iff` compares feasible budgets under the cap and designated unit gains. `integral_positive` tests eventual finite feasibility. `all_orders` realizes each positive algebraic threshold and positive integer exponent up to constant factors. `Double.simulate` allows a factor two in cost. These estimates do not determine an exact leading coefficient or the infinite-threshold deletion laws. |
| [THREE-LIMIT](notes/THREE-LIMIT.md) | Later `integer_images` supplies an arithmetic approximation for a resonant target in identity-block coordinates. `coordinates` factors a general field matrix and `resonant` derives the necessary compatibility for points in the closure. The controlled coefficients are signed integers. The final nonnegative count correction, optimization over limiting data, coefficient classification and sharp remainder for prescribed triples need further arguments. |
| [TWO](notes/TWO.md) | `rational_exponents` and `price_scaled` treat explicit orders and matching scaling bounds. `WeakCertificate.linear` supplies a sufficient certificate. The converse for general orders and the entire real equilibrium dichotomy need separate proofs. |
| [THREE](notes/THREE.md) | `joint_spectrum` and `exact_price` program first times t+2 and allow varying finite alphabets in the price. Later `fixed_price` preserves the per-letter orders. `sharp_order` has a finite horizon and a stated size threshold. |
| [CONTRACTIONS](notes/CONTRACTIONS.md) | `ambient_minimum` uses a nonempty finite guard type. `unguarded` assumes time one is observed. `exact_cost` requires at least two factors and at least three choices. Padding can be chosen at each requested bound. |
| [BLOCKS](notes/BLOCKS.md) | The mixed-budget results and the newer `clip` lemma address composition and finite stabilization. I found no deduction from these alone of the full prescribed failure-set classification, particularly for countably many labels. |

## Evidence checked

The three historical receipts contained 19, 45 and 96 project modules including their respective audit modules. The plans, source module names, main object names and checker traces agreed. I verified the saved hashes against the corresponding working copies and checked the notes manifest. [StageAudit source archive](evidence/stage/source.tar.gz) traverses local declarations in 95 imported modules. The [stage log](evidence/stage/build.log) reports 2,075 declarations and 1,526 theorem constants including generated ones. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`. These totals are overlapping snapshots and include compiler-generated declarations.

The build wrapper checks the bounded helper’s plan. Both build and replay use a systemd scope with 6 GiB aggregate memory and zero swap. The saved checker run uses LeanChecker with built imports. The dependency checkout and Mathlib cache were reused. This evidence supports local kernel replay against those imports. A cold reconstruction of all dependencies and a second kernel implementation would be different checks.

## Review summary

| Severity | Count | Status |
| --- | --- | --- |
| Critical | 0 | Pass |
| High | 0 | Pass |
| Medium | 2 | Evidence handling |
| Low | 1 | Documentation |

**Verdict** Approve the scoped mathematical statements reviewed here. Qualify the historical evidence and preserve the distinction between these statements and the full written dossier.

# Weighted paths, sharp halfspace bounds and simultaneous order costs on forests

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md) · [Preflight source](https://github.com/graviterra/reconstruction-proofs/tree/654c1c689c39da5369dfa3bb295b27db235e8499/05-forest) · [Registration scope](../README.md#palomar-preflight-and-intake)

[Scope](COVERAGE.md) · [Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

Example 2, Lemma 5, Corollary 8, Theorem 11 geometric interpretation, the 3-sun in Section 7 and Sections 8 through 10, Proposition 14, Theorem 15, Lemma 16, Theorem 17 and results from the cut supplement

We prove that every winning word on a finite weighted forest admits a distribution on orders with all expected costs bounded by the exact neighbor prefixes. The same distribution gives a witness order for each nonnegative integer price vector. The proof uses simultaneous local credits from a fixed point, a finite coupling that preserves vertex marginals and an estimate for the largest ratio of expected cost to available credit. We also prove the characterization of equality in the base bound by bipartiteness, the exact star integral criterion, the obstruction to simultaneous integer splits, the prefix inequality for nonnegative integer thresholds, sharp halfspace bounds for face barycenters, the 3-sun obstruction to relying on activation charges alone and a cut bound for two induced forests.

## From a winning word to a simultaneous order law

1. The minimum hit count needed to overcome a specified set of losses is monotone. A two-row obstruction gives a floor inequality on its increments.
2. That inequality produces feasible response boxes. Kakutani's theorem applied to rank tables yields a common system of edge probabilities. Tightened box bounds force strict growth along two consecutive arrows.
3. A finite grid realizes all the needed incoming probabilities. On a forest a product of calibrated edge kernels preserves each local law. Swapping two samples across the unique bridge proves the mixed moment identity.
4. A maximal-ratio argument bounds conditional and unconditional costs together. The order count on a positive-mass sample follows by finite unfolding along its rank function.

The complete statement is [forest_win](TetraStereo/TreeBound.lean). The preceding forest_budget gives the corresponding combinatorial theorem, and [forest_cut](TetraStereo/ForestCut.lean) applies it twice with a fixed first block. The presence of a common threshold on bipartite graphs does not supply the conditional moment identity used for forests.

## Independent rounding and the cut supplement

The product law in [RandomOrders](TetraStereo/RandomOrders.lean) covers the real and integer reductions of Lemma 5. For every compatible set of comparisons on positive edges, their joint probability equals the product of the prescribed one-edge probabilities. Every vertex has mean path count within budget.

The supplementary proofs begin with [prefix budgets](TetraStereo/Prefix.lean). [CutComplete](TetraStereo/CutComplete.lean) derives a single price vector and strict inequalities on every cut from a hypothetical minimal counterexample. [Rounded](TetraStereo/Rounded.lean) and [PrefixSearch](TetraStereo/PrefixSearch.lean) prove the stronger certificate and verify its search over nested optimal hit sets. A failed search rules out only this prefix certificate.

## Comparison targets

- [Graviterra.Delay.no_split](TetraStereo/Obstruction.lean#L22)
- [Graviterra.Delay.threshold_prefix](TetraStereo/Threshold.lean#L235)
- [Graviterra.Delay.cut_clip](TetraStereo/Threshold.lean#L374)
- [Graviterra.Delay.leaf_increment](TetraStereo/Star.lean#L106)
- [Graviterra.Delay.star_win](TetraStereo/Star.lean#L200)
- [Graviterra.Delay.star_criterion](TetraStereo/Star.lean#L499)
- [Graviterra.Delay.residual_star](TetraStereo/Star.lean#L566)
- [Graviterra.Delay.response_box](TetraStereo/Credit.lean#L101)
- [Graviterra.Delay.fixed_credit](TetraStereo/Credit.lean#L122)
- [Graviterra.Delay.nested_order](TetraStereo/Credit.lean#L210)
- [Graviterra.Delay.exists_credit](TetraStereo/CreditExists.lean#L94)
- [Graviterra.Delay.tree_product](TetraStereo/Coupling.lean#L170)
- [Graviterra.Delay.tree_law](TetraStereo/Coupling.lean#L285)
- [Graviterra.Delay.threshold_law](TetraStereo/ThresholdLaw.lean#L54)
- [Graviterra.Delay.nested_costs](TetraStereo/Forest.lean#L84)
- [Graviterra.Delay.forest_budget](TetraStereo/TreeBound.lean#L198)
- [Graviterra.Delay.forest_win](TetraStereo/TreeBound.lean#L253)
- [Graviterra.Delay.two_stars](TetraStereo/Cuts.lean#L96)
- [Graviterra.Delay.cut_order](TetraStereo/Cuts.lean#L221)
- [Graviterra.Delay.cut_separator](TetraStereo/Cuts.lean#L421)
- [Graviterra.Delay.least_prefix](TetraStereo/Cuts.lean#L470)
- [Graviterra.Delay.forest_cut](TetraStereo/ForestCut.lean#L106)
- [Graviterra.Delay.triangle_thirteen](TetraStereo/DelayExamples.lean#L22)
- [Graviterra.Delay.common_threshold](TetraStereo/DelayExamples.lean#L73)
- [Graviterra.Delay.halfspace_bound](TetraStereo/Halfspaces.lean#L68)
- [Graviterra.Delay.halfspace_sharp](TetraStereo/Halfspaces.lean#L97)
- [Graviterra.Delay.sun_gap](TetraStereo/SunGap.lean#L22)
- [Graviterra.Delay.bipartite_threshold](TetraStereo/Bipartite.lean#L22)
- [Graviterra.Delay.bipartite_exact](TetraStereo/Cost.lean#L85)
- [Graviterra.Delay.Prefix.budget_exists](TetraStereo/Prefix.lean#L133)
- [Graviterra.Delay.Prefix.trim_hits](TetraStereo/Prefix.lean#L162)
- [Graviterra.Delay.Prefix.assertion_iff](TetraStereo/Prefix.lean#L193)
- [Graviterra.Delay.Prefix.universal_iff](TetraStereo/Prefix.lean#L227)
- [Graviterra.Delay.Prefix.assembled](TetraStereo/Joined.lean#L61)
- [Graviterra.Delay.Prefix.cut_law](TetraStereo/Blocks.lean#L109)
- [Graviterra.Delay.Prefix.Law.average](TetraStereo/CutComplete.lean#L18)
- [Graviterra.Delay.Prefix.minimal_cuts](TetraStereo/CutComplete.lean#L42)
- [Graviterra.Delay.Prefix.rounded_test](TetraStereo/Rounded.lean#L29)
- [Graviterra.Delay.Prefix.successful_cut_rounded](TetraStereo/Rounded.lean#L55)
- [Graviterra.Delay.Prefix.prune](TetraStereo/Prune.lean#L19)
- [Graviterra.Delay.Prefix.mixed_edge](TetraStereo/CutExamples.lean#L68)
- [Graviterra.Delay.Prefix.rounded_path](TetraStereo/CutExamples.lean#L128)
- [Graviterra.Delay.Prefix.cyclic](TetraStereo/Cyclic.lean#L18)
- [Graviterra.Delay.Prefix.independent_rounding](TetraStereo/RandomOrders.lean#L71)
- [Graviterra.Delay.Prefix.tops_exist](TetraStereo/TopChain.lean#L72)
- [Graviterra.Delay.Prefix.prefix_search](TetraStereo/PrefixSearch.lean#L18)
- [Graviterra.Delay.Prefix.full_prefix_passes](TetraStereo/PrefixSearch.lean#L71)

The word is expanded into positions. Testing short subsets suffices for the prefix theorem. In the star theorem a subset specifies the leaves before the center. In the forest theorem each positive edge is a bridge witnessed by a cut, an order is an injective rank function, and the count recurrence holds on every sample of positive mass. The joint law is obtained by multiplying calibrated edge kernels and proving independence across a deleted edge. Halfspace sharpness uses the standard simplex. The cut results cover clipping, concatenation, two induced forests, a simultaneous integer price separator and least-prefix iteration. The three examples use integer units of 1/10, 1/352 and 1/20, respectively, and prove legality over the reals. The universal equality is treated here through its equivalence to the universal prefix assertion. The [integer-delay paper](https://hexagonmath.org/2612.06621v1) settles that equality separately. Paper 5 extends the simultaneous bound to arbitrary graphs in [Theorem 18](../05-subsets/README.md).

The [Kakutani proof](TetraStereo/Kakutani.lean) is a port from Lean 4.35.0 of [harfe’s fixed-point development](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c). The port consolidates six source modules, updates imports and adapts proofs for Lean 4.37.1. Its MIT license and attribution are retained in the source.

The graph and activation lemmas in [Graph](TetraStereo/Replication/Graph.lean), [Bounds](TetraStereo/Replication/Bounds.lean) and [Sun](TetraStereo/Sun.lean) are local ports from the [Lean 4.28.0 archive](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication). The [two-level construction](TetraStereo/Cost.lean) adapts DelayBasic.lean from that archive. The Sun module collects the 3-sun proof in dependency order, qualifies the route type and updates conditional rewrite lemmas.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

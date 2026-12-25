# Weighted paths, sharp halfspace bounds and simultaneous order costs on forests

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Paper 5 on Hexagon](https://hexagonmath.org/2612.06670v1) · [Research edition](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Proof index](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/palomar/delay.md)

[Scope](COVERAGE.md) · [Comparison statements](Challenge.lean) · [Metadata](formalization.yaml) · [Verification](verification/README.md)

**On a finite weighted forest, one distribution on orders bounds every expected loaded count by the exact neighbor prefix.** Theorem 17 uses a word expanded into positions, with repeated copies indexed separately. The [multiplicity version](../05-words/README.md) states a companion result on the original alphabet.

The weights $q_{ik}$ are symmetric nonnegative integers with zero diagonal. Every positive edge is the only edge crossing some cut. Each real gain is at most one, and each position has at most one positive row. For distinct rows $i,k$, every subset of at most $q_{ik}+1$ positions gives at least one of them a nonpositive total. Each row's total on the whole word strictly exceeds its nonnegative integer threshold $r_i$.

Let $N_i$ count the positions with positive gain on row $i$. The neighbor prefix $M_i$ is the fewest of these positions whose gains together exceed $r_i$ plus the losses on all positive positions of neighboring rows. An order has distinct natural ranks $f(i)$. For every sample of positive probability the counts satisfy

$$
x_i=1+r_i+\sum_{k:f(k)<f(i)}q_{ki}x_k.
$$

The finite distribution satisfies $\mathbb E[x_i]\le M_i\le N_i$ for all rows. For each nonnegative integer price vector $c$, the theorem also supplies a positive-probability order with $\sum_i c_i x_i\le\sum_i c_i N_i$. The order may depend on the prices.

## From a winning word to a simultaneous order law

1. The minimum hit count needed to overcome a specified set of losses is monotone. A two-row obstruction gives a floor inequality on its increments.
2. That inequality produces feasible response boxes. Kakutani's theorem applied to rank tables yields a common system of edge probabilities. Tightened box bounds force strict growth along two consecutive arrows.
3. A finite grid realizes all the needed incoming probabilities. On a forest a product of calibrated edge kernels preserves each local law. Swapping two samples across the unique bridge proves the mixed moment identity.
4. A maximal-ratio argument bounds conditional and unconditional costs together. The order count on a positive-mass sample follows by finite unfolding along its rank function.

**Zero prefix budgets.** The standalone [response_box](TetraStereo/Credit.lean#L101) theorem bounds $q_{ij}p_{ij}$ by the natural-number quotient

$$
\frac{F_j(S_{ji}\cup\{i\})-F_j(S_{ji})}{F_i(S_{ij})}.
$$

Lean defines natural-number division by zero to return zero. If the sending row has $F_i(S_{ij})=0$ on a positive edge $q_{ij}>0$, the bound forces $p_{ij}=0$ and hence $p_{ji}=1$. This holds even when row $j$ has a positive increment and row $i$ sends no load. In [forest_budget](TetraStereo/TreeBound.lean#L198), positive base demands and monotonicity give $F_i(U)\ge b_i>0$. In [forest_win](TetraStereo/TreeBound.lean#L253), the [prefix bound](TetraStereo/Threshold.lean#L248) gives $F_i(U)\ge 1+r_i>0$. Thus all denominators in these two applications are positive.

The complete statement is [forest_win](TetraStereo/TreeBound.lean). The preceding `forest_budget` starts from positive base demands and monotone prefix bounds satisfying the floor inequalities. Under an additional bound on the cost crossing the cut, [forest_cut](TetraStereo/ForestCut.lean) applies it to two induced forests in a fixed block order, with a scale factor for the second block.

## Related results in Paper 5

- Example 2 verifies a triangle with a unit-score word of length 13 and cost 13 for every order. Under pair exclusions on all short multisets, Corollary 8 bounds the length of any legal strict win below by the vertex count plus the sum of edge weights. Equality is attainable exactly when the positive edges form a bipartite graph.
- Take a nonempty finite family of points whose barycenter lies in each of $d$ open halfspaces. For an integer $h\ge2$, if the family has fewer than $\sum_{k=0}^{d-1} h^k$ points, some nonempty subset of size at most $h$ has its barycenter in two of the halfspaces. The geometric form of Theorem 11 includes a sharp example on a standard simplex.
- The 3-sun has a feasible array of activation charges with total row budget 42 and exact strict delay 44. Proposition 14 exhibits a separate obstruction to simultaneous integer splits even though a mixture of two orders meets the hit budgets.
- For a star, each choice of leaves before the center determines the counts. Theorem 15 equates feasibility of a mixture, feasibility for every nonnegative integer price vector and an integral test. The prefix inequality of Lemma 16 also yields bounds on residual stars and on two stars subject to a cut condition.
- On bipartite graphs the local growth condition permits a common threshold realizing the prescribed edge probabilities. A three-edge example has joint probability $1/2$, larger than $(3/4)^3$. The forest proof uses an additional conditional moment identity.

## Independent rounding and the cut supplement

The product law in [RandomOrders](TetraStereo/RandomOrders.lean) covers the real and integer reductions of Lemma 5. For a loss matrix $L$ satisfying `Form`, the hypotheses are either a nonnegative real vector with $1+Lx\le x$ or a nonnegative integer vector with $Ln<n$ coordinatewise. The resulting order law bounds the mean path counts by the corresponding vector. For each set of oriented positive edges containing no opposite pair, the joint comparison probability equals the product of the prescribed one-edge probabilities.

The [cut supplement](https://github.com/graviterra/mathematics/blob/main/preprints/reconstruction/2026-12-22/CUTS.md) uses legality on all short multisets for the full [prefix assertion](TetraStereo/Prefix.lean). Trimming hits gives the equivalent hit-count formulation. Pruning removes losses on nonneighbors' hits and unassigned positions while preserving legality. The universal prefix assertion is equivalent to the unrestricted order lower bound. The [integer-delay paper](https://hexagonmath.org/2612.06621v1) establishes that bound separately. See [Theorem 18](../05-subsets/README.md) for the simultaneous result on arbitrary graphs under subset tests.

The cut arguments use clipping, concatenation and averaging. [CutComplete](TetraStereo/CutComplete.lean) derives a single integer price vector and strict inequalities on every nontrivial cut from a hypothetical minimal counterexample. [Rounded](TetraStereo/Rounded.lean) and [PrefixSearch](TetraStereo/PrefixSearch.lean) prove a stronger sufficient condition and verify the search over nested optimal hit sets. The search yields a least feasible prefix vector or rules out this particular certificate.

### What the three cut examples establish

All three examples verify legality over the reals using exact integer gain units.

- **[Mixed edge](TetraStereo/CutExamples.lean#L68), unit 1/10.** Both singleton-first cut tests fail, since the charge 4 exceeds the respective budgets 3 and 2. Neither order's counts, $(1,4)$ or $(4,1)$, fit the hit budgets $(2,3)$. Giving the orders weights $2/3$ and $1/3$ respectively meets both budgets exactly in expectation.
- **[Rounded path](TetraStereo/CutExamples.lean#L128), unit 1/20.** The middle row's block charge 2 exceeds its ordinary prefix demand 1. The rounded inequalities still hold. Visiting rows in order $0,2,1$ gives counts $(1,3,1)$ within the full budgets $(2,4,1)$.
- **[Cyclic example](TetraStereo/Cyclic.lean#L18), unit 1/352.** The cut charge at row 3 equals its budget of 11. Mixing the count vectors $(1,5,2,9)$ and $(6,1,1,9)$ with weights $3/4$ and $1/4$ gives $(9/4,4,7/4,9)$, within $(4,4,2,11)$. No simultaneous integer split fits those same budgets.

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

## Source credits

The [Kakutani proof](TetraStereo/Kakutani.lean) is a port from Lean 4.35.0 of [harfe’s fixed-point development](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c). The port consolidates six source modules, updates imports and adapts proofs for Lean 4.37.1. Its MIT license and attribution are retained in the source.

The graph and activation lemmas in [Graph](TetraStereo/Replication/Graph.lean), [Bounds](TetraStereo/Replication/Bounds.lean) and [Sun](TetraStereo/Sun.lean) are local ports from the [Lean 4.28.0 archive](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication). The [two-level construction](TetraStereo/Cost.lean) adapts DelayBasic.lean from that archive. The Sun module collects the 3-sun proof in dependency order, qualifies the route type and updates conditional rewrite lemmas.

The research byline credits Michael J Reale and ChatGPT Astra. The human contributor directed the work. AI assistance included mathematics, formalization, writing and verification.

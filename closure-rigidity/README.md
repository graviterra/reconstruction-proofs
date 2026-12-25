# Graviterra · When does one observation determine every future experiment?

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra · 25 December 2026

[Paper and research notes](https://github.com/graviterra/mathematics/tree/main/preprints/closure-rigidity/2026-12-25) · [All 93 statements and proofs](THEOREMS.md) · [Local verification](verification/README.md) · [Sources and hashes](verification/source.sha256)

## The question

Suppose the only surviving observation is which labels can be added to each set without altering any single-probe maximum. Can we predict this observation for longer experiments, even if the numerical scores, probe names and number of probes have been lost?

The answer has a two-copy test. For a closure C fixing the empty set, call X avoiding at i when i lies outside C(X). A family covers A if its union contains A. A cover is compatible if each of its sets X also satisfies A ⊆ C(X ∪ {i}). In both tests every set must avoid i. **Every pair of avoiding sets must admit a compatible pair covering their union.** Replacement is allowed. On finite sets one can test just maximal unions of copoints. The proof on infinite sets maximizes a finite matrix of inclusions.

The hypothesis compares all realizations of C at budget two. Testing a single score table at two budgets gives different information. With the pair condition, the entire future closure can be recovered by asking whether A admits a cover using as many sets as the budget.

## Statement guide

All budgets in the paper include words of positive length **at most** the budget. A different rival can cover a target on each word. For weak rankings, strict preference means weak preference in one direction and failure in the other. The Pareto assumption preserves all unanimous weak comparisons, with strict improvement if any letter improves strictly. Labels and alphabets may be infinite for the general pair result. The finite additive model uses nonnegative integer counts and scores. Word permutations have the same sum.

| Paper | Checked result and assumptions | Start here |
|---|---|---|
| Theorem 1 | `universal_pair` compares real additive agreement at two with agreement of all Pareto rules through every positive budget. `amplify` proves the closure implication. `two_copies` gives the finite natural-score version. | [Envelopes](TetraStereo/Envelopes.lean), [PairTest](TetraStereo/PairTest.lean), [Universality](TetraStereo/Universality.lean) |
| Theorem 2 | Possible wins correspond to covers and necessary wins to compatible covers. One binary table attains the lower endpoint for all targets. For the upper endpoint an integer table depends on the target and horizon. A lexicographic table needs only the target. | [WordOrder](TetraStereo/WordOrder.lean), [Envelopes](TetraStereo/Envelopes.lean), [LexWords](TetraStereo/LexWords.lean) |
| Proposition 3 | On finite ground sets `pair_iff_maximal` and `maximal_two_iff_all` test maximal unions by copoints with equal enlarged sets. `four_replacement` gives a four-label example. | [PairTest](TetraStereo/PairTest.lean) |
| Corollary 4 | Under anti-exchange, rigidity is equivalent to singleton witnesses. `unary_stable` and the Pareto property explain stability. | [Spectrum](TetraStereo/Spectrum.lean), [Columns](TetraStereo/Columns.lean) |
| Theorem 5 | `permanent_iff` tests existence of one finite natural-score realization hiding a target forever. `late_one`, `late_exact` and `lateRelease` exhibit inevitable release with no uniform deadline. | [Permanent](TetraStereo/Permanent.lean), [LateRelease](TetraStereo/LateRelease.lean) |
| Theorem 6 | `fixed_order_spectrum` at each positive N gives exactly the cover criterion for first release at N, along with a separate permanent realization. The initial implication is assumed, with the target absent and the individual orders strict. `target_refinement` makes a chosen finite horizon tie-free while preserving all comparisons against that target relevant to release. | [Universality](TetraStereo/Universality.lean), [StrictOrders](TetraStereo/StrictOrders.lean), [StrictRays](TetraStereo/StrictRays.lean) |
| Theorem 7 | `strict_winning_ray` and `strict_primitive_delay` require a prescribed support covering the rivals and a private rival per support letter. The isolation budget B must include the specified vector. The tie-free horizon L may be larger. The table may depend on both. | [ExactTimes](TetraStereo/ExactTimes.lean), [StrictRays](TetraStereo/StrictRays.lean) |
| Theorem 8 | `isolation_price` bounds the largest adverse gaps in either direction in units of the positive integer margin. `no_global_ray` needs at least two probes. | [Leakage](TetraStereo/Leakage.lean) |
| Theorem 9 | `strict_iff_coloring` and `additive_iff_abstract` compare feasibility at each positive number of colors. An active target must have a least premise at every budget in the finite horizon. The pieces are decreasing and union is pointwise. | [Agreement](TetraStereo/Agreement.lean), [Filtration](TetraStereo/Filtration.lean), [Exact](TetraStereo/Exact.lean) |
| Corollary 10 | Assume all targets active with least premises at one. Pair omissions recover a graph without isolated vertices, the full sequence of closures and the strict refinement cost. Incidence columns realize each graph with the minimum probe count. | [Decode](TetraStereo/Decode.lean), [Network](TetraStereo/Network.lean), [Incidence](TetraStereo/Incidence.lean) |

The [declaration index](THEOREMS.md) includes intermediate and supporting results. Several mathematical statements use a conjunction or combine separately checked implications. Minimization statements are expressed through feasibility at each candidate budget or number of colors.

## Lineage and release scope

The score definitions and supporting finite-budget work build on [the earlier comparison](../04-strict/README.md) for [One more copy](https://hexagonmath.org/pdf/2612.06669v1). This directory is an independent research project and uses no imports from that sibling project. Its selection excludes all four old targets, including the unrelated calculation with three first wins. The sibling project and the historical submission inventory remain intact. This local verification makes no assertion of public registry acceptance.

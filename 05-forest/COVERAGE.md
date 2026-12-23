# Paper 5 · Weighted paths, joint margins and integer delay

**Michael J Reale, Ph.D. and ChatGPT Astra (AI)** · Graviterra

[Manuscript](https://github.com/graviterra/mathematics/blob/340eb06d84a75202bb7d98f8c9bbce17e10fc7d3/preprints/reconstruction/2026-12-22/delay/article.pdf) · [Earlier Lean archive](https://github.com/graviterra/stereolib/tree/416ef296bbcfe1cd9a39bcbd6043dd874c7225f2/TetraStereo/Replication) · [Cut supplement](https://github.com/graviterra/mathematics/blob/4b218a02a14317b460354ce7febdc3dc3324ba85/preprints/reconstruction/2026-12-22/CUTS.md)

The archive references use the file stem followed by the short declaration name. These identify evidence from the Lean 4.28 development. They include supporting lemmas. The separate Lean 4.37.1 project in this directory adds proofs of Example 2, the geometric interpretation of Theorem 11, the 3-sun calculation, the results in Sections 8 through 10 and the cut supplement. The independent rounding argument of Lemma 5 has a separate comparison target. The package contains the full 3-sun development and copies of the graph and bounds libraries from the companion Paper 5 project. Numbering includes Example 2.

| Result | Lean declarations or remaining work |
|---|---|
| Theorem 1 | GraphMargin.graph_margin, graph_mixture, graph_delay and the earlier Graviterra.Delay.graph_margin. The latter combines the results in one statement. |
| Example 2 | DelayTriangle.triangle_delay and SplitDense.delay_dense give the general lower bound. New triangle_thirteen verifies the sample table, word and all order costs. |
| Lemma 3 | GraphTables.reduce_table for normalized positive margin. The normalization appears in the proof of the main result. |
| Lemma 4 | GraphUniform.uniform_reduce for unit positive gains. The requisite row rescaling is in GraphMargin.delay_bound. |
| Lemma 5 | GraphNormal.normal and supplied_normal, with GraphSeed.seed for integer demands. The proof eliminates one mixed edge at a time. Prefix.independent_rounding retains both outcomes with their exact ray probabilities and proves the simultaneous mean bound and independence of edge orientations. |
| Lemma 6 | DelayTriangleActive.activation_rows, SplitFlow.direct and SplitFlow.rank. Removing unnecessary charges on nonedges preserves the inequalities. |
| Theorem 7 | SplitBound.delay_cut_bound and delay_cut_packing. |
| Corollary 8 | DelayBasic.bipartite_paths, bipartite_delay and DelayRigidity.delay_base_rigidity. New bipartite_exact shows that every legal winning word obeys the base bound, equality forces bipartiteness and a bipartition yields an attaining table. Cost.bipartite_paths supplies the attaining order for the path bound. The same lower bound applies to every ordered table. |
| Corollary 9 | SplitExact.odd_cycle_delay. |
| Lemma 10 | SplitPotential.potential and SplitDense.delay_potential. |
| Theorem 11 | SplitDense.delay_dense and SplitHeavy.heavy_edge_delay. New halfspace_bound applies to arbitrary points and open affine inequalities. New halfspace_sharp realizes the extremal example on a standard simplex in barycentric coordinates. |
| Theorem 12 | DelayTrade.trade_iff and DelayTrade.unrestricted_iff. |
| Theorem 13 | SplitDichotomy.order_iff_priced, order_iff_bounded, cone_amplification, gap_dichotomy. New sun_gap combines the explicit 42-charge array, the least order at cost 44, a legal winning table and the unrestricted lower bound from DelayExact.unrestricted and DelaySun.gap. |
| Proposition 14 | New no_split comparison. Four probe types and all short words, with both order vectors and the integer split obstruction. |
| Theorem 15 | New star_criterion and star_win comparisons. The mixture is indexed by the subset of leaves placed before the center. Leaf orders within each part make no contribution. Integer prices and the integral are explicit. |
| Lemma 16 | New threshold_prefix proves the floor inequality for nonnegative integer thresholds on every edge of any graph. The leaf_increment comparison gives the positive-part estimate. |
| Theorem 17 | New forest_win proves the winning-word theorem including the exact neighbor budget, order law, simultaneous expectations, and positive-mass order for every integer price. The stronger forest_budget uses positive base demands and monotone prefix functions satisfying the edge inequalities. The proof combines response_box, fixed_credit, exists_credit, threshold_law, tree_product, tree_law, nested_order and nested_costs. The graph hypothesis specifies a cut separating the endpoints of each positive edge with no other edge across it. This is the bridge definition of a forest. |
| Section 10, cycles | New fixed_credit proves strict growth along a pair of successive arrows for tightened responses. New nested_order gives a linear order from these local growth bounds. New bipartite_threshold proves finite common-threshold realization by orders with the exact prescribed marginals. New common_threshold proves the three-edge correlation calculation. |
| Section 11 | GraphExtrema.graph_extrema and GraphPentagon.example_value. |
| Cut supplement | New cut_clip, cut_order, cut_separator and least_prefix comparisons cover clipping, independent concatenation, one integer price vector for all cuts, and the prefix algorithm. New forest_cut obtains integer counts and independent ordered samples for two induced forests from the monotone prefix laws, with arbitrary cross weights. Prefix.universal_iff identifies the universal prefix assertion with the order lower bound. Prefix.cut_law, Law.average and minimal_cuts derive the cut, averaging and common-price statements. Prefix.rounded_test, tops_exist, prefix_search and full_prefix_passes verify the stronger test from the sorted gains through the final order bound, including the least feasible vector and failure case. Prefix.mixed_edge, cyclic and rounded_path prove the three examples. |

The word comparisons use columns as expanded positions. A prohibition on all short words implies the prohibition on short subsets used for the prefix bound. Each residual star uses a fixed preceding set of vertices. In the two-star comparison the within-block counts are written in the star formula and every edge across the cut contributes in the displayed direction. The general integer-delay equality is treated separately. This project proves its equivalence to the prefix assertion and the conditional restrictions on any minimal counterexample.

The [Kakutani proof](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c) is an external MIT-licensed dependency ported to Lean 4.37.1 in Kakutani.lean. The adapted file retains harfe's copyright notice and license. CreditExists.lean applies it to the convex hull of compatible responses.

The archived graph and bounds libraries are also present in the extension project as dependencies. The principal comparisons for Theorems 1 through 13 are in the companion graph package. A named archive lemma does not imply that it was a top-level comparator target.

No publication or registry action was performed.

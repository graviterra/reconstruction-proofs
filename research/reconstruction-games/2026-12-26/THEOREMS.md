# Graviterra · Theorem finder

Use this index to find the exact Lean statement behind a claim. The links point to source lines in the [verified release](VERIFY.md). Consult [coverage](COVERAGE.md) for the scope of each note. Names below are taken directly from source, with enclosing namespaces omitted. Private lemmas appear as well. This text index does not count generated constants.

## Starting points

* The [value characterization](#gameuniform), [action and repetition bounds](#gameclassification), [fixed placement](#paddingrectangle) and [narrow-window optimum](#rectangularoptimal) concern one specified algebraic value.
* [Prescribed laws](#lawexistence), [contrast bounds](#contrastgrowth) and [sharp rates](#scalewitness) use the duplicate-action table.
* [GAMES all guarantees](#binarytheorem), [rules of play](#synthesissecurity), [cost classification](#synthesisspectrum), [sharp remainder](#asymptoticspectrum) and [effective search](#asymptoticeffective).
* [Binary values](#gamebinaryvalues), [spectral extrema](#spectralextremal) and [behavioral guarantees](#spectraluniform) have different hypotheses.
* [Threshold orders](#closurefrontier), [charged rounds](#closurerounds), [integer approximation](#limituniform), [infinite threshold](#depthclosure), [rational endpoint](#endpointclassification) and [frequency costs](#spectraltwospectrum) describe different cost problems.
* [Polynomial encoding](#smallencoding), [least denominator bits](#precisionbits), [zero and positive prices](#maskdichotomy), [integer profile spectrum](#infinitespectrumall) and [the hub](#hubclosure).
* [Isolation upper bound](#framingupper), [power gap](#isolationpacking), [linear criterion](#linearlimit), [deletion conditioning](#axismargins) and [exact finite example](#fourcheck).
* [Joint first wins](#closurejoint), [hidden rivals](#closureambient), [finite block programs](#closurefinite) and [countable block programs](#closurecountable) concern closures.

## AbsorbingCount

[`restrict_endings`](lean/TetraStereo/AbsorbingCount.lean#L16) · [`flip_endings`](lean/TetraStereo/AbsorbingCount.lean#L24) · [`active`](lean/TetraStereo/AbsorbingCount.lean#L30) · [`paired_map`](lean/TetraStereo/AbsorbingCount.lean#L34) · [`two_per_row`](lean/TetraStereo/AbsorbingCount.lean#L56) · [`absorbing_lower`](lean/TetraStereo/AbsorbingCount.lean#L61) · [`paired`](lean/TetraStereo/AbsorbingCount.lean#L67)

## AbsorbingCycle

[`closed_equalizers`](lean/TetraStereo/AbsorbingCycle.lean#L12) · [`orbit_full`](lean/TetraStereo/AbsorbingCycle.lean#L41) · [`paired_cycle`](lean/TetraStereo/AbsorbingCycle.lean#L53) · [`cycle_contradiction`](lean/TetraStereo/AbsorbingCycle.lean#L66)

## AbsorbingEven

[`full_degree_solver`](lean/TetraStereo/AbsorbingEven.lean#L11) · [`paired_odd`](lean/TetraStereo/AbsorbingEven.lean#L32) · [`even_absorbing_lower`](lean/TetraStereo/AbsorbingEven.lean#L45) · [`sparse_absorption`](lean/TetraStereo/AbsorbingEven.lean#L53)

## AbsorbingRank

[`linQ_rank`](lean/TetraStereo/AbsorbingRank.lean#L15) · [`degree_le_rank`](lean/TetraStereo/AbsorbingRank.lean#L27) · [`limit_rank`](lean/TetraStereo/AbsorbingRank.lean#L51) · [`row_signs`](lean/TetraStereo/AbsorbingRank.lean#L57) · [`sign_core`](lean/TetraStereo/AbsorbingRank.lean#L73)

## AbsorbingRecursive

[`value_entry`](lean/TetraStereo/AbsorbingRecursive.lean#L16) · [`discount_limit`](lean/TetraStereo/AbsorbingRecursive.lean#L22) · [`signs`](lean/TetraStereo/AbsorbingRecursive.lean#L37) · [`paid_bound`](lean/TetraStereo/AbsorbingRecursive.lean#L48) · [`paid_core`](lean/TetraStereo/AbsorbingRecursive.lean#L55) · [`stochastic_recursive`](lean/TetraStereo/AbsorbingRecursive.lean#L65)

## AbsorbingSupport

[`gap_eq`](lean/TetraStereo/AbsorbingSupport.lean#L14) · [`gap_lin`](lean/TetraStereo/AbsorbingSupport.lean#L19) · [`degree_le_rank`](lean/TetraStereo/AbsorbingSupport.lean#L23) · [`limit_rank`](lean/TetraStereo/AbsorbingSupport.lean#L47) · [`row_signs`](lean/TetraStereo/AbsorbingSupport.lean#L53) · [`sign_core`](lean/TetraStereo/AbsorbingSupport.lean#L70) · [`restrict_endings`](lean/TetraStereo/AbsorbingSupport.lean#L89) · [`active`](lean/TetraStereo/AbsorbingSupport.lean#L98) · [`paired_map`](lean/TetraStereo/AbsorbingSupport.lean#L102) · [`two_per_row`](lean/TetraStereo/AbsorbingSupport.lean#L124) · [`absorbing_lower`](lean/TetraStereo/AbsorbingSupport.lean#L129)

## AbsorbingWeighted

[`swap`](lean/TetraStereo/AbsorbingWeighted.lean#L33) · [`gap_limit`](lean/TetraStereo/AbsorbingWeighted.lean#L38) · [`restrict_win`](lean/TetraStereo/AbsorbingWeighted.lean#L58) · [`positive_limit`](lean/TetraStereo/AbsorbingWeighted.lean#L89) · [`extract_pos`](lean/TetraStereo/AbsorbingWeighted.lean#L128) · [`rev`](lean/TetraStereo/AbsorbingWeighted.lean#L187) · [`extract`](lean/TetraStereo/AbsorbingWeighted.lean#L192)

## AsymptoticApprox

[`fit_mono`](lean/TetraStereo/AsymptoticApprox.lean#L18) · [`Run.approx`](lean/TetraStereo/AsymptoticApprox.lean#L25)

## AsymptoticBezout

[`read_add`](lean/TetraStereo/AsymptoticBezout.lean#L16) · [`read_sub`](lean/TetraStereo/AsymptoticBezout.lean#L19) · [`read_scale`](lean/TetraStereo/AsymptoticBezout.lean#L22) · [`read_sum`](lean/TetraStereo/AsymptoticBezout.lean#L25) · [`pivot_dvd`](lean/TetraStereo/AsymptoticBezout.lean#L39) · [`pivot_null`](lean/TetraStereo/AsymptoticBezout.lean#L49) · [`update_null`](lean/TetraStereo/AsymptoticBezout.lean#L59)

## AsymptoticBlock

[`score_time`](lean/TetraStereo/AsymptoticBlock.lean#L34) · [`score_scale`](lean/TetraStereo/AsymptoticBlock.lean#L40) · [`score_plus`](lean/TetraStereo/AsymptoticBlock.lean#L43) · [`disjoin`](lean/TetraStereo/AsymptoticBlock.lean#L47) · [`score_own`](lean/TetraStereo/AsymptoticBlock.lean#L51) · [`block_score`](lean/TetraStereo/AsymptoticBlock.lean#L62) · [`off_score`](lean/TetraStereo/AsymptoticBlock.lean#L68) · [`own_ok`](lean/TetraStereo/AsymptoticBlock.lean#L71) · [`block_zero`](lean/TetraStereo/AsymptoticBlock.lean#L78) · [`block_ok`](lean/TetraStereo/AsymptoticBlock.lean#L85) · [`block_inert`](lean/TetraStereo/AsymptoticBlock.lean#L94)

## AsymptoticBound

[`bounded_fit`](lean/TetraStereo/AsymptoticBound.lean#L14)

## AsymptoticCandidates

[`sparse_onto`](lean/TetraStereo/AsymptoticCandidates.lean#L22) · [`candidate_onto`](lean/TetraStereo/AsymptoticCandidates.lean#L36) · [`candidate_algebraic`](lean/TetraStereo/AsymptoticCandidates.lean#L45)

## AsymptoticCap

[`cap_eventual`](lean/TetraStereo/AsymptoticCap.lean#L24) · [`Cap.sound`](lean/TetraStereo/AsymptoticCap.lean#L32)

## AsymptoticCaption

[`bounded_iff`](lean/TetraStereo/AsymptoticCaption.lean#L35)

## AsymptoticCertified

[`Cutoff.sound`](lean/TetraStereo/AsymptoticCertified.lean#L16)

## AsymptoticCloning

[`clone_cheap`](lean/TetraStereo/AsymptoticCloning.lean#L17) · [`clone_spike`](lean/TetraStereo/AsymptoticCloning.lean#L43) · [`cheap_of_budget`](lean/TetraStereo/AsymptoticCloning.lean#L51)

## AsymptoticCompiled

[`compile_iff`](lean/TetraStereo/AsymptoticCompiled.lean#L18)

## AsymptoticContraction

[`mass_le`](lean/TetraStereo/AsymptoticContraction.lean#L25) · [`score_bound`](lean/TetraStereo/AsymptoticContraction.lean#L29) · [`last_lower`](lean/TetraStereo/AsymptoticContraction.lean#L41) · [`contraction_certificate`](lean/TetraStereo/AsymptoticContraction.lean#L51) · [`contraction`](lean/TetraStereo/AsymptoticContraction.lean#L68)

## AsymptoticControl

[`mv_bound`](lean/TetraStereo/AsymptoticControl.lean#L14) · [`mv_diff`](lean/TetraStereo/AsymptoticControl.lean#L20) · [`balance`](lean/TetraStereo/AsymptoticControl.lean#L25) · [`Law.transverse`](lean/TetraStereo/AsymptoticControl.lean#L41)

## AsymptoticCorrection

[`shift_lattice`](lean/TetraStereo/AsymptoticCorrection.lean#L14) · [`positive_correction`](lean/TetraStereo/AsymptoticCorrection.lean#L27)

## AsymptoticCutoff

[`Transit.sound`](lean/TetraStereo/AsymptoticCutoff.lean#L23) · [`cutoff_eventual`](lean/TetraStereo/AsymptoticCutoff.lean#L60)

## AsymptoticDefect

[`Law.defect`](lean/TetraStereo/AsymptoticDefect.lean#L19)

## AsymptoticDenominator

[`denom_pos`](lean/TetraStereo/AsymptoticDenominator.lean#L19) · [`clearRow_cast`](lean/TetraStereo/AsymptoticDenominator.lean#L22) · [`clearRow_iff`](lean/TetraStereo/AsymptoticDenominator.lean#L29) · [`rational_iff`](lean/TetraStereo/AsymptoticDenominator.lean#L44)

## AsymptoticDown

[`integer_subset`](lean/TetraStereo/AsymptoticDown.lean#L23) · [`correction_of_closure`](lean/TetraStereo/AsymptoticDown.lean#L63)

## AsymptoticDual

[`certificate`](lean/TetraStereo/AsymptoticDual.lean#L11) · [`dual`](lean/TetraStereo/AsymptoticDual.lean#L29) · [`strict_dual`](lean/TetraStereo/AsymptoticDual.lean#L51)

## AsymptoticEffective

[`stageLP_test`](lean/TetraStereo/AsymptoticEffective.lean#L24) · [`stageLP_eq`](lean/TetraStereo/AsymptoticEffective.lean#L33) · [`stage_iff`](lean/TetraStereo/AsymptoticEffective.lean#L45) · [`effective_search`](lean/TetraStereo/AsymptoticEffective.lean#L53)

## AsymptoticElimination

[`residual_advance`](lean/TetraStereo/AsymptoticElimination.lean#L21) · [`sweep_exact`](lean/TetraStereo/AsymptoticElimination.lean#L42) · [`inner`](lean/TetraStereo/AsymptoticElimination.lean#L63)

## AsymptoticEnumeration

[`Test.integral_bound`](lean/TetraStereo/AsymptoticEnumeration.lean#L15) · [`Test.box`](lean/TetraStereo/AsymptoticEnumeration.lean#L28) · [`Test.naturals`](lean/TetraStereo/AsymptoticEnumeration.lean#L34) · [`Forms.eval`](lean/TetraStereo/AsymptoticEnumeration.lean#L41) · [`Test.image`](lean/TetraStereo/AsymptoticEnumeration.lean#L46)

## AsymptoticExpression

[`equations_iff`](lean/TetraStereo/AsymptoticExpression.lean#L25) · [`relation_iff`](lean/TetraStereo/AsymptoticExpression.lean#L49)

## AsymptoticExterior

[`shear`](lean/TetraStereo/AsymptoticExterior.lean#L14) · [`column_volume`](lean/TetraStereo/AsymptoticExterior.lean#L36) · [`thin`](lean/TetraStereo/AsymptoticExterior.lean#L51)

## AsymptoticFit

[`Test.fit`](lean/TetraStereo/AsymptoticFit.lean#L14)

## AsymptoticFormula

[`Forms.mul'`](lean/TetraStereo/AsymptoticFormula.lean#L19) · [`Forms.sub`](lean/TetraStereo/AsymptoticFormula.lean#L22) · [`Forms.sum`](lean/TetraStereo/AsymptoticFormula.lean#L26) · [`Forms.total`](lean/TetraStereo/AsymptoticFormula.lean#L34) · [`iff`](lean/TetraStereo/AsymptoticFormula.lean#L47) · [`trivial`](lean/TetraStereo/AsymptoticFormula.lean#L50) · [`pure`](lean/TetraStereo/AsymptoticFormula.lean#L53) · [`conj`](lean/TetraStereo/AsymptoticFormula.lean#L58) · [`some_mem`](lean/TetraStereo/AsymptoticFormula.lean#L71) · [`all_mem`](lean/TetraStereo/AsymptoticFormula.lean#L79) · [`all`](lean/TetraStereo/AsymptoticFormula.lean#L87) · [`le`](lean/TetraStereo/AsymptoticFormula.lean#L91) · [`eq`](lean/TetraStereo/AsymptoticFormula.lean#L95)

## AsymptoticFreeRows

[`down_iff`](lean/TetraStereo/AsymptoticFreeRows.lean#L19) · [`on_whole`](lean/TetraStereo/AsymptoticFreeRows.lean#L44) · [`demand_eq`](lean/TetraStereo/AsymptoticFreeRows.lean#L51) · [`forget_free`](lean/TetraStereo/AsymptoticFreeRows.lean#L56)

## AsymptoticGenerator

[`update_fix`](lean/TetraStereo/AsymptoticGenerator.lean#L10) · [`solve_null`](lean/TetraStereo/AsymptoticGenerator.lean#L32) · [`solve_fixed`](lean/TetraStereo/AsymptoticGenerator.lean#L44) · [`solve_exact`](lean/TetraStereo/AsymptoticGenerator.lean#L53)

## AsymptoticInterior

[`ok_sum`](lean/TetraStereo/AsymptoticInterior.lean#L15) · [`ok_plus`](lean/TetraStereo/AsymptoticInterior.lean#L20) · [`drain_nonneg`](lean/TetraStereo/AsymptoticInterior.lean#L23) · [`wide_kernel`](lean/TetraStereo/AsymptoticInterior.lean#L31) · [`interior`](lean/TetraStereo/AsymptoticInterior.lean#L51)

## AsymptoticLayer

[`score_mono`](lean/TetraStereo/AsymptoticLayer.lean#L12) · [`score_bound_below`](lean/TetraStereo/AsymptoticLayer.lean#L17) · [`score_interpolate`](lean/TetraStereo/AsymptoticLayer.lean#L25) · [`scale_rows`](lean/TetraStereo/AsymptoticLayer.lean#L33) · [`served`](lean/TetraStereo/AsymptoticLayer.lean#L47) · [`extension`](lean/TetraStereo/AsymptoticLayer.lean#L61)

## AsymptoticLeading

[`Run.leading`](lean/TetraStereo/AsymptoticLeading.lean#L28) · [`finite_threshold`](lean/TetraStereo/AsymptoticLeading.lean#L55)

## AsymptoticLifting

[`NaturalPlus`](lean/TetraStereo/AsymptoticLifting.lean#L18) · [`positive_of_counts`](lean/TetraStereo/AsymptoticLifting.lean#L25) · [`eval_plus`](lean/TetraStereo/AsymptoticLifting.lean#L29) · [`near_sum`](lean/TetraStereo/AsymptoticLifting.lean#L33) · [`scale_reverse`](lean/TetraStereo/AsymptoticLifting.lean#L37) · [`eval_mask_scale`](lean/TetraStereo/AsymptoticLifting.lean#L49) · [`lift_last`](lean/TetraStereo/AsymptoticLifting.lean#L61)

## AsymptoticLine

[`line_id`](lean/TetraStereo/AsymptoticLine.lean#L23) · [`Test.closed`](lean/TetraStereo/AsymptoticLine.lean#L25) · [`one_block`](lean/TetraStereo/AsymptoticLine.lean#L44) · [`Test.lower`](lean/TetraStereo/AsymptoticLine.lean#L87)

## AsymptoticLinearWindow

[`bounded_test`](lean/TetraStereo/AsymptoticLinearWindow.lean#L17) · [`fit_iff`](lean/TetraStereo/AsymptoticLinearWindow.lean#L46)

## AsymptoticLocal

[`block_lift`](lean/TetraStereo/AsymptoticLocal.lean#L17) · [`score_near`](lean/TetraStereo/AsymptoticLocal.lean#L49) · [`child_size`](lean/TetraStereo/AsymptoticLocal.lean#L54)

## AsymptoticMargins

[`power_margin`](lean/TetraStereo/AsymptoticMargins.lean#L15) · [`free_margin`](lean/TetraStereo/AsymptoticMargins.lean#L26) · [`charge_margin`](lean/TetraStereo/AsymptoticMargins.lean#L41)

## AsymptoticOffset

[`tune`](lean/TetraStereo/AsymptoticOffset.lean#L13) · [`different`](lean/TetraStereo/AsymptoticOffset.lean#L24) · [`obstruct_spacing`](lean/TetraStereo/AsymptoticOffset.lean#L37)

## AsymptoticOptima

[`clip_down`](lean/TetraStereo/AsymptoticOptima.lean#L17) · [`Profile.variational`](lean/TetraStereo/AsymptoticOptima.lean#L46) · [`Leading.variational`](lean/TetraStereo/AsymptoticOptima.lean#L73)

## AsymptoticOptimum

[`program_test`](lean/TetraStereo/AsymptoticOptimum.lean#L22) · [`small_delta`](lean/TetraStereo/AsymptoticOptimum.lean#L35) · [`Run.optimum`](lean/TetraStereo/AsymptoticOptimum.lean#L41)

## AsymptoticOrder

[`size_step`](lean/TetraStereo/AsymptoticOrder.lean#L12) · [`Run.upper`](lean/TetraStereo/AsymptoticOrder.lean#L26) · [`Run.lower`](lean/TetraStereo/AsymptoticOrder.lean#L46) · [`Run.integral`](lean/TetraStereo/AsymptoticOrder.lean#L66)

## AsymptoticPairing

[`full_basis`](lean/TetraStereo/AsymptoticPairing.lean#L16) · [`gram_nonzero`](lean/TetraStereo/AsymptoticPairing.lean#L27) · [`gram_int`](lean/TetraStereo/AsymptoticPairing.lean#L48)

## AsymptoticPlan

[`simple_sharp`](lean/TetraStereo/AsymptoticPlan.lean#L21)

## AsymptoticPlans

[`SharpPlan.prepend`](lean/TetraStereo/AsymptoticPlans.lean#L12) · [`small_pair`](lean/TetraStereo/AsymptoticPlans.lean#L43) · [`sharp_plans`](lean/TetraStereo/AsymptoticPlans.lean#L56)

## AsymptoticPoly

[`pivot_field`](lean/TetraStereo/AsymptoticPoly.lean#L16) · [`eliminate_all`](lean/TetraStereo/AsymptoticPoly.lean#L29) · [`project_all`](lean/TetraStereo/AsymptoticPoly.lean#L64) · [`closed_possible`](lean/TetraStereo/AsymptoticPoly.lean#L68)

## AsymptoticPositive

[`positive_min`](lean/TetraStereo/AsymptoticPositive.lean#L10) · [`positive_uniform`](lean/TetraStereo/AsymptoticPositive.lean#L21) · [`positive_closure`](lean/TetraStereo/AsymptoticPositive.lean#L54)

## AsymptoticPrice

[`root_bounds`](lean/TetraStereo/AsymptoticPrice.lean#L20) · [`root_limit`](lean/TetraStereo/AsymptoticPrice.lean#L28) · [`Program.upper`](lean/TetraStereo/AsymptoticPrice.lean#L35) · [`Run.sandwich`](lean/TetraStereo/AsymptoticPrice.lean#L58)

## AsymptoticProfile

[`row_mem`](lean/TetraStereo/AsymptoticProfile.lean#L37) · [`block_mem`](lean/TetraStereo/AsymptoticProfile.lean#L41) · [`score_form`](lean/TetraStereo/AsymptoticProfile.lean#L44) · [`test_correct`](lean/TetraStereo/AsymptoticProfile.lean#L50) · [`test_margin`](lean/TetraStereo/AsymptoticProfile.lean#L61) · [`test_profile`](lean/TetraStereo/AsymptoticProfile.lean#L68)

## AsymptoticProject

[`Forms.keep`](lean/TetraStereo/AsymptoticProject.lean#L26) · [`Forms.coord`](lean/TetraStereo/AsymptoticProject.lean#L30) · [`Test.elim`](lean/TetraStereo/AsymptoticProject.lean#L36) · [`Test.free`](lean/TetraStereo/AsymptoticProject.lean#L62)

## AsymptoticPropagation

[`Law.slope`](lean/TetraStereo/AsymptoticPropagation.lean#L20) · [`cascade`](lean/TetraStereo/AsymptoticPropagation.lean#L39) · [`Spike.couple`](lean/TetraStereo/AsymptoticPropagation.lean#L66)

## AsymptoticRecover

[`recover`](lean/TetraStereo/AsymptoticRecover.lean#L19)

## AsymptoticRepair

[`untouched_of_zero`](lean/TetraStereo/AsymptoticRepair.lean#L18) · [`whole_iff`](lean/TetraStereo/AsymptoticRepair.lean#L37)

## AsymptoticResonance

[`resonance_iff`](lean/TetraStereo/AsymptoticResonance.lean#L14)

## AsymptoticRestrict

[`eval_scale`](lean/TetraStereo/AsymptoticRestrict.lean#L15) · [`total_scale`](lean/TetraStereo/AsymptoticRestrict.lean#L19) · [`score_ceiling`](lean/TetraStereo/AsymptoticRestrict.lean#L22) · [`drain_ceiling`](lean/TetraStereo/AsymptoticRestrict.lean#L27) · [`scaled_margin`](lean/TetraStereo/AsymptoticRestrict.lean#L32) · [`scaled_shortfall`](lean/TetraStereo/AsymptoticRestrict.lean#L44) · [`future_sum`](lean/TetraStereo/AsymptoticRestrict.lean#L59) · [`future_win`](lean/TetraStereo/AsymptoticRestrict.lean#L64) · [`future_integral`](lean/TetraStereo/AsymptoticRestrict.lean#L71)

## AsymptoticRobust

[`normalized_eq`](lean/TetraStereo/AsymptoticRobust.lean#L21) · [`rate_bound`](lean/TetraStereo/AsymptoticRobust.lean#L28) · [`closure_rates`](lean/TetraStereo/AsymptoticRobust.lean#L48)

## AsymptoticRounding

[`eval_near`](lean/TetraStereo/AsymptoticRounding.lean#L17) · [`lift_real`](lean/TetraStereo/AsymptoticRounding.lean#L23) · [`lift_correct`](lean/TetraStereo/AsymptoticRounding.lean#L65)

## AsymptoticSearch

[`closed_plane`](lean/TetraStereo/AsymptoticSearch.lean#L16) · [`Leading.halts`](lean/TetraStereo/AsymptoticSearch.lean#L36) · [`Pass.exact`](lean/TetraStereo/AsymptoticSearch.lean#L45)

## AsymptoticSharp

[`signed_sharp`](lean/TetraStereo/AsymptoticSharp.lean#L21) · [`SharpPlan.sharp`](lean/TetraStereo/AsymptoticSharp.lean#L48) · [`endpoint_sharp`](lean/TetraStereo/AsymptoticSharp.lean#L58) · [`sharp_prescription`](lean/TetraStereo/AsymptoticSharp.lean#L84)

## AsymptoticSingle

[`half_gap`](lean/TetraStereo/AsymptoticSingle.lean#L14) · [`cheap_integer`](lean/TetraStereo/AsymptoticSingle.lean#L29) · [`Law.spike_one`](lean/TetraStereo/AsymptoticSingle.lean#L37) · [`Law.spike`](lean/TetraStereo/AsymptoticSingle.lean#L65)

## AsymptoticSpacing

[`spacing`](lean/TetraStereo/AsymptoticSpacing.lean#L16)

## AsymptoticSpectrum

[`SharpRealized.full`](lean/TetraStereo/AsymptoticSpectrum.lean#L32) · [`sharp_spectrum`](lean/TetraStereo/AsymptoticSpectrum.lean#L49)

## AsymptoticSpike

[`Cheap.mono`](lean/TetraStereo/AsymptoticSpike.lean#L17) · [`paired`](lean/TetraStereo/AsymptoticSpike.lean#L22) · [`Law.spike_high`](lean/TetraStereo/AsymptoticSpike.lean#L55)

## AsymptoticSplit

[`eval_flip`](lean/TetraStereo/AsymptoticSplit.lean#L23) · [`mask_eval`](lean/TetraStereo/AsymptoticSplit.lean#L27) · [`mask_fix`](lean/TetraStereo/AsymptoticSplit.lean#L32) · [`core_kernel`](lean/TetraStereo/AsymptoticSplit.lean#L41) · [`strict_multipliers`](lean/TetraStereo/AsymptoticSplit.lean#L58) · [`weighted`](lean/TetraStereo/AsymptoticSplit.lean#L71)

## AsymptoticStability

[`Law.stable`](lean/TetraStereo/AsymptoticStability.lean#L14)

## AsymptoticStage

[`concrete_iff`](lean/TetraStereo/AsymptoticStage.lean#L26) · [`stageProfile_iff`](lean/TetraStereo/AsymptoticStage.lean#L37) · [`test_concrete`](lean/TetraStereo/AsymptoticStage.lean#L45) · [`test_stage`](lean/TetraStereo/AsymptoticStage.lean#L57)

## AsymptoticStep

[`step`](lean/TetraStereo/AsymptoticStep.lean#L11) · [`project`](lean/TetraStereo/AsymptoticStep.lean#L48)

## AsymptoticTable

[`directions_full`](lean/TetraStereo/AsymptoticTable.lean#L19) · [`eqRows_full`](lean/TetraStereo/AsymptoticTable.lean#L23)

## AsymptoticThreshold

[`integer_threshold`](lean/TetraStereo/AsymptoticThreshold.lean#L21)

## AsymptoticTrial

[`Run.cut`](lean/TetraStereo/AsymptoticTrial.lean#L19) · [`trial_termination`](lean/TetraStereo/AsymptoticTrial.lean#L46) · [`Trial.sound`](lean/TetraStereo/AsymptoticTrial.lean#L60)

## AsymptoticTwoPoint

[`diff_pair`](lean/TetraStereo/AsymptoticTwoPoint.lean#L19) · [`Law.two_point`](lean/TetraStereo/AsymptoticTwoPoint.lean#L29)

## AsymptoticVariational

[`Variational.nn`](lean/TetraStereo/AsymptoticVariational.lean#L28) · [`Correct.mono`](lean/TetraStereo/AsymptoticVariational.lean#L34) · [`Variational.capped`](lean/TetraStereo/AsymptoticVariational.lean#L39) · [`support_clip`](lean/TetraStereo/AsymptoticVariational.lean#L60) · [`clip_nn`](lean/TetraStereo/AsymptoticVariational.lean#L64) · [`score_clip`](lean/TetraStereo/AsymptoticVariational.lean#L68)

## AsymptoticWindowFit

[`fit_test`](lean/TetraStereo/AsymptoticWindowFit.lean#L18)

## AsymptoticWitness

[`score_add`](lean/TetraStereo/AsymptoticWitness.lean#L11) · [`gain_at_zero`](lean/TetraStereo/AsymptoticWitness.lean#L16) · [`vanish`](lean/TetraStereo/AsymptoticWitness.lean#L32) · [`repair`](lean/TetraStereo/AsymptoticWitness.lean#L39) · [`witness`](lean/TetraStereo/AsymptoticWitness.lean#L56)

## AxisBounds

[`singular_bound`](lean/TetraStereo/AxisBounds.lean#L12) · [`except`](lean/TetraStereo/AxisBounds.lean#L31) · [`Spaced.normalize`](lean/TetraStereo/AxisBounds.lean#L39) · [`refinement`](lean/TetraStereo/AxisBounds.lean#L52)

## AxisBox

[`estimate`](lean/TetraStereo/AxisBox.lean#L20) · [`boxes`](lean/TetraStereo/AxisBox.lean#L29)

## AxisDeletion

[`isolates_test`](lean/TetraStereo/AxisDeletion.lean#L18) · [`delete_any`](lean/TetraStereo/AxisDeletion.lean#L34) · [`scaled`](lean/TetraStereo/AxisDeletion.lean#L59) · [`spectral_packing`](lean/TetraStereo/AxisDeletion.lean#L72)

## AxisGram

[`herm`](lean/TetraStereo/AxisGram.lean#L12) · [`svd`](lean/TetraStereo/AxisGram.lean#L17) · [`width_le`](lean/TetraStereo/AxisGram.lean#L36) · [`Spaced.spectrum`](lean/TetraStereo/AxisGram.lean#L44)

## AxisMargins

[`margin`](lean/TetraStereo/AxisMargins.lean#L12) · [`optimal_margins`](lean/TetraStereo/AxisMargins.lean#L57) · [`optimal_axes`](lean/TetraStereo/AxisMargins.lean#L70)

## AxisRotate

[`entries`](lean/TetraStereo/AxisRotate.lean#L12) · [`contract`](lean/TetraStereo/AxisRotate.lean#L17) · [`Spaced.rotated`](lean/TetraStereo/AxisRotate.lean#L23)

## BellmanSecurity

[`joint_shift`](lean/TetraStereo/BellmanSecurity.lean#L16) · [`next_joint`](lean/TetraStereo/BellmanSecurity.lean#L21) · [`DiscountSaddle.steps`](lean/TetraStereo/BellmanSecurity.lean#L29) · [`propagate_lower`](lean/TetraStereo/BellmanSecurity.lean#L44) · [`propagate_upper`](lean/TetraStereo/BellmanSecurity.lean#L61) · [`DiscountSaddle.estimates`](lean/TetraStereo/BellmanSecurity.lean#L78) · [`DiscountSaddle.security`](lean/TetraStereo/BellmanSecurity.lean#L98) · [`DiscountSaddle.value`](lean/TetraStereo/BellmanSecurity.lean#L114)

## BellmanSeries

[`bound_nonneg`](lean/TetraStereo/BellmanSeries.lean#L16) · [`reward_le`](lean/TetraStereo/BellmanSeries.lean#L19) · [`joint_bound`](lean/TetraStereo/BellmanSeries.lean#L26) · [`stage_bound`](lean/TetraStereo/BellmanSeries.lean#L34) · [`weight_sum`](lean/TetraStereo/BellmanSeries.lean#L45) · [`paid_bound`](lean/TetraStereo/BellmanSeries.lean#L53) · [`series_joint`](lean/TetraStereo/BellmanSeries.lean#L64) · [`step_sum`](lean/TetraStereo/BellmanSeries.lean#L74) · [`payoff_rec`](lean/TetraStereo/BellmanSeries.lean#L88)

## BinaryBlocks

[`Counts.flipped`](lean/TetraStereo/BinaryBlocks.lean#L17) · [`tally`](lean/TetraStereo/BinaryBlocks.lean#L22) · [`blocking`](lean/TetraStereo/BinaryBlocks.lean#L30) · [`speed`](lean/TetraStereo/BinaryBlocks.lean#L39) · [`clone_pos`](lean/TetraStereo/BinaryBlocks.lean#L55) · [`clone_mass`](lean/TetraStereo/BinaryBlocks.lean#L58) · [`clone_action`](lean/TetraStereo/BinaryBlocks.lean#L63) · [`right_equal`](lean/TetraStereo/BinaryBlocks.lean#L71) · [`right_fast`](lean/TetraStereo/BinaryBlocks.lean#L84) · [`left_equal`](lean/TetraStereo/BinaryBlocks.lean#L101) · [`kernel`](lean/TetraStereo/BinaryBlocks.lean#L111)

## BinaryClosure

[`implements_signs`](lean/TetraStereo/BinaryClosure.lean#L19) · [`simultaneous`](lean/TetraStereo/BinaryClosure.lean#L35)

## BinaryLaws

[`cloned_field`](lean/TetraStereo/BinaryLaws.lean#L14) · [`near`](lean/TetraStereo/BinaryLaws.lean#L35) · [`fast`](lean/TetraStereo/BinaryLaws.lean#L44) · [`all_limits`](lean/TetraStereo/BinaryLaws.lean#L51)

## BinaryPattern

[`entry`](lean/TetraStereo/BinaryPattern.lean#L31) · [`separated`](lean/TetraStereo/BinaryPattern.lean#L41) · [`swapped`](lean/TetraStereo/BinaryPattern.lean#L56) · [`transpose_code`](lean/TetraStereo/BinaryPattern.lean#L61) · [`nonconst`](lean/TetraStereo/BinaryPattern.lean#L70) · [`in_field`](lean/TetraStereo/BinaryPattern.lean#L79)

## BinaryPrimes

[`relative`](lean/TetraStereo/BinaryPrimes.lean#L13) · [`large`](lean/TetraStereo/BinaryPrimes.lean#L25)

## BinarySecure

[`rank_null`](lean/TetraStereo/BinarySecure.lean#L17) · [`nullity`](lean/TetraStereo/BinarySecure.lean#L21) · [`unity`](lean/TetraStereo/BinarySecure.lean#L69) · [`secure`](lean/TetraStereo/BinarySecure.lean#L77)

## BinaryTheorem

[`compile_game`](lean/TetraStereo/BinaryTheorem.lean#L40) · [`binary_game`](lean/TetraStereo/BinaryTheorem.lean#L79)

## ClosureAlgebraic

[`signs`](lean/TetraStereo/ClosureAlgebraic.lean#L22) · [`from_binary`](lean/TetraStereo/ClosureAlgebraic.lean#L54) · [`algebraic_boundary`](lean/TetraStereo/ClosureAlgebraic.lean#L91) · [`threshold_spectrum`](lean/TetraStereo/ClosureAlgebraic.lean#L101)

## ClosureAmbient

[`power_closed`](lean/TetraStereo/ClosureAmbient.lean#L33) · [`generated`](lean/TetraStereo/ClosureAmbient.lean#L37) · [`generator_closed`](lean/TetraStereo/ClosureAmbient.lean#L48) · [`powered`](lean/TetraStereo/ClosureAmbient.lean#L55) · [`cut_generates`](lean/TetraStereo/ClosureAmbient.lean#L80) · [`coatom`](lean/TetraStereo/ClosureAmbient.lean#L89) · [`readout_iff`](lean/TetraStereo/ClosureAmbient.lean#L109) · [`padded_power`](lean/TetraStereo/ClosureAmbient.lean#L137) · [`duplicate_iff`](lean/TetraStereo/ClosureAmbient.lean#L167) · [`realize_ambient`](lean/TetraStereo/ClosureAmbient.lean#L196) · [`ambient_minimum`](lean/TetraStereo/ClosureAmbient.lean#L271) · [`history_iff`](lean/TetraStereo/ClosureAmbient.lean#L288) · [`promote`](lean/TetraStereo/ClosureAmbient.lean#L305) · [`unguarded`](lean/TetraStereo/ClosureAmbient.lean#L312) · [`irreducible`](lean/TetraStereo/ClosureAmbient.lean#L355)

## ClosureAntichain

[`primitive_coat`](lean/TetraStereo/ClosureAntichain.lean#L46) · [`mem_row`](lean/TetraStereo/ClosureAntichain.lean#L67) · [`row_size`](lean/TetraStereo/ClosureAntichain.lean#L70) · [`trace`](lean/TetraStereo/ClosureAntichain.lean#L76) · [`guard_covered`](lean/TetraStereo/ClosureAntichain.lean#L87) · [`certificate_forced`](lean/TetraStereo/ClosureAntichain.lean#L91) · [`decode`](lean/TetraStereo/ClosureAntichain.lean#L107) · [`universal`](lean/TetraStereo/ClosureAntichain.lean#L136)

## ClosureBlocks

[`packs`](lean/TetraStereo/ClosureBlocks.lean#L17) · [`compose`](lean/TetraStereo/ClosureBlocks.lean#L44) · [`mixed_closed`](lean/TetraStereo/ClosureBlocks.lean#L75) · [`trim`](lean/TetraStereo/ClosureBlocks.lean#L92) · [`clip`](lean/TetraStereo/ClosureBlocks.lean#L106) · [`corner`](lean/TetraStereo/ClosureBlocks.lean#L122) · [`corner_single`](lean/TetraStereo/ClosureBlocks.lean#L152)

## ClosureCell

[`core_size`](lean/TetraStereo/ClosureCell.lean#L58) · [`size`](lean/TetraStereo/ClosureCell.lean#L72) · [`clean`](lean/TetraStereo/ClosureCell.lean#L77) · [`private_iff`](lean/TetraStereo/ClosureCell.lean#L83) · [`core_inj`](lean/TetraStereo/ClosureCell.lean#L87) · [`fill_one`](lean/TetraStereo/ClosureCell.lean#L97) · [`spare`](lean/TetraStereo/ClosureCell.lean#L125) · [`only_core`](lean/TetraStereo/ClosureCell.lean#L134) · [`no_filler`](lean/TetraStereo/ClosureCell.lean#L144) · [`single_core`](lean/TetraStereo/ClosureCell.lean#L151) · [`incomparable`](lean/TetraStereo/ClosureCell.lean#L167) · [`sub_center`](lean/TetraStereo/ClosureCell.lean#L194) · [`sub_tip`](lean/TetraStereo/ClosureCell.lean#L198) · [`ts_card`](lean/TetraStereo/ClosureCell.lean#L206) · [`center_box`](lean/TetraStereo/ClosureCell.lean#L211) · [`tip_unique`](lean/TetraStereo/ClosureCell.lean#L231) · [`pair`](lean/TetraStereo/ClosureCell.lean#L244) · [`isolated`](lean/TetraStereo/ClosureCell.lean#L254) · [`distinct`](lean/TetraStereo/ClosureCell.lean#L278)

## ClosureColors

[`color_iff`](lean/TetraStereo/ClosureColors.lean#L27) · [`designated`](lean/TetraStereo/ClosureColors.lean#L47)

## ClosureCompression

[`target`](lean/TetraStereo/ClosureCompression.lean#L31) · [`coarse`](lean/TetraStereo/ClosureCompression.lean#L36) · [`win_lift`](lean/TetraStereo/ClosureCompression.lean#L65) · [`win_small`](lean/TetraStereo/ClosureCompression.lean#L101) · [`owner`](lean/TetraStereo/ClosureCompression.lean#L122) · [`can_cover`](lean/TetraStereo/ClosureCompression.lean#L130) · [`no_cycle`](lean/TetraStereo/ClosureCompression.lean#L146) · [`truncated`](lean/TetraStereo/ClosureCompression.lean#L195) · [`compressed`](lean/TetraStereo/ClosureCompression.lean#L212)

## ClosureCountable

[`small_model`](lean/TetraStereo/ClosureCountable.lean#L20) · [`downward`](lean/TetraStereo/ClosureCountable.lean#L44) · [`all_addresses`](lean/TetraStereo/ClosureCountable.lean#L85)

## ClosureCover

[`halve`](lean/TetraStereo/ClosureCover.lean#L21) · [`sampling`](lean/TetraStereo/ClosureCover.lean#L46) · [`patterns`](lean/TetraStereo/ClosureCover.lean#L80) · [`enough`](lean/TetraStereo/ClosureCover.lean#L114)

## ClosureCycles

[`inc_eq`](lean/TetraStereo/ClosureCycles.lean#L51) · [`fromForbidden`](lean/TetraStereo/ClosureCycles.lean#L54) · [`includes`](lean/TetraStereo/ClosureCycles.lean#L60) · [`nonface`](lean/TetraStereo/ClosureCycles.lean#L78) · [`exists_rotate`](lean/TetraStereo/ClosureCycles.lean#L93) · [`cyclic`](lean/TetraStereo/ClosureCycles.lean#L98) · [`step_group`](lean/TetraStereo/ClosureCycles.lean#L103) · [`step_diff`](lean/TetraStereo/ClosureCycles.lean#L105) · [`apart`](lean/TetraStereo/ClosureCycles.lean#L108) · [`reset`](lean/TetraStereo/ClosureCycles.lean#L111) · [`next_high`](lean/TetraStereo/ClosureCycles.lean#L130) · [`disjoint`](lean/TetraStereo/ClosureCycles.lean#L133) · [`one_high`](lean/TetraStereo/ClosureCycles.lean#L137)

## ClosureDegree

[`zero_profile`](lean/TetraStereo/ClosureDegree.lean#L24) · [`gap`](lean/TetraStereo/ClosureDegree.lean#L32) · [`inactive`](lean/TetraStereo/ClosureDegree.lean#L48) · [`alternative_block`](lean/TetraStereo/ClosureDegree.lean#L63) · [`mask_right`](lean/TetraStereo/ClosureDegree.lean#L112) · [`mask_left`](lean/TetraStereo/ClosureDegree.lean#L120) · [`neutral`](lean/TetraStereo/ClosureDegree.lean#L132) · [`critical_degree`](lean/TetraStereo/ClosureDegree.lean#L167) · [`as_matrix`](lean/TetraStereo/ClosureDegree.lean#L238) · [`release_degree`](lean/TetraStereo/ClosureDegree.lean#L261)

## ClosureDoubling

[`separate`](lean/TetraStereo/ClosureDoubling.lean#L36) · [`pair`](lean/TetraStereo/ClosureDoubling.lean#L43) · [`cross`](lean/TetraStereo/ClosureDoubling.lean#L54) · [`all_rivals`](lean/TetraStereo/ClosureDoubling.lean#L64) · [`diagonal`](lean/TetraStereo/ClosureDoubling.lean#L78) · [`sum_pair`](lean/TetraStereo/ClosureDoubling.lean#L83) · [`contract`](lean/TetraStereo/ClosureDoubling.lean#L89) · [`expand`](lean/TetraStereo/ClosureDoubling.lean#L101) · [`fractional`](lean/TetraStereo/ClosureDoubling.lean#L116) · [`simulate`](lean/TetraStereo/ClosureDoubling.lean#L144)

## ClosureExponential

[`block_size`](lean/TetraStereo/ClosureExponential.lean#L27) · [`fixed`](lean/TetraStereo/ClosureExponential.lean#L41) · [`visible`](lean/TetraStereo/ClosureExponential.lean#L94) · [`spent`](lean/TetraStereo/ClosureExponential.lean#L97) · [`legal_whole`](lean/TetraStereo/ClosureExponential.lean#L112) · [`realization`](lean/TetraStereo/ClosureExponential.lean#L127) · [`upper`](lean/TetraStereo/ClosureExponential.lean#L168) · [`one`](lean/TetraStereo/ClosureExponential.lean#L175) · [`rows`](lean/TetraStereo/ClosureExponential.lean#L189) · [`lower`](lean/TetraStereo/ClosureExponential.lean#L220) · [`exact_cost`](lean/TetraStereo/ClosureExponential.lean#L261)

## ClosureFinite

[`unit_address`](lean/TetraStereo/ClosureFinite.lean#L20) · [`necessary_shape`](lean/TetraStereo/ClosureFinite.lean#L67) · [`necessary_exempts`](lean/TetraStereo/ClosureFinite.lean#L80) · [`radius_sizes`](lean/TetraStereo/ClosureFinite.lean#L92) · [`characterized`](lean/TetraStereo/ClosureFinite.lean#L99) · [`realize_finite`](lean/TetraStereo/ClosureFinite.lean#L120) · [`classify`](lean/TetraStereo/ClosureFinite.lean#L147) · [`classify_arbitrary`](lean/TetraStereo/ClosureFinite.lean#L157)

## ClosureFixed

[`star`](lean/TetraStereo/ClosureFixed.lean#L28) · [`fixedPos`](lean/TetraStereo/ClosureFixed.lean#L42) · [`fixedWin`](lean/TetraStereo/ClosureFixed.lean#L47) · [`fixedSame`](lean/TetraStereo/ClosureFixed.lean#L56) · [`sameModel`](lean/TetraStereo/ClosureFixed.lean#L74) · [`forced`](lean/TetraStereo/ClosureFixed.lean#L78) · [`gap_one`](lean/TetraStereo/ClosureFixed.lean#L87) · [`plain_bound`](lean/TetraStereo/ClosureFixed.lean#L101) · [`fixed_bound`](lean/TetraStereo/ClosureFixed.lean#L123) · [`fixed_price`](lean/TetraStereo/ClosureFixed.lean#L149)

## ClosureFrontier

[`spectrum`](lean/TetraStereo/ClosureFrontier.lean#L19) · [`dimension_bound`](lean/TetraStereo/ClosureFrontier.lean#L36)

## ClosureHistory

[`join_insert`](lean/TetraStereo/ClosureHistory.lean#L28) · [`join_mono`](lean/TetraStereo/ClosureHistory.lean#L33) · [`join_image`](lean/TetraStereo/ClosureHistory.lean#L37) · [`certificate_card`](lean/TetraStereo/ClosureHistory.lean#L82) · [`mem_cert`](lean/TetraStereo/ClosureHistory.lean#L88) · [`empty_allowed`](lean/TetraStereo/ClosureHistory.lean#L92) · [`time_le`](lean/TetraStereo/ClosureHistory.lean#L97) · [`finite_events`](lean/TetraStereo/ClosureHistory.lean#L111) · [`legal_cut`](lean/TetraStereo/ClosureHistory.lean#L116) · [`allowed`](lean/TetraStereo/ClosureHistory.lean#L124) · [`required`](lean/TetraStereo/ClosureHistory.lean#L139) · [`grow`](lean/TetraStereo/ClosureHistory.lean#L150) · [`sufficient`](lean/TetraStereo/ClosureHistory.lean#L164) · [`legal_iff`](lean/TetraStereo/ClosureHistory.lean#L215) · [`all_union`](lean/TetraStereo/ClosureHistory.lean#L228) · [`generate`](lean/TetraStereo/ClosureHistory.lean#L240) · [`full_boxes`](lean/TetraStereo/ClosureHistory.lean#L270) · [`pad`](lean/TetraStereo/ClosureHistory.lean#L305) · [`positioned`](lean/TetraStereo/ClosureHistory.lean#L323) · [`extract`](lean/TetraStereo/ClosureHistory.lean#L341) · [`boxes_iff`](lean/TetraStereo/ClosureHistory.lean#L366) · [`inverse`](lean/TetraStereo/ClosureHistory.lean#L379)

## ClosureIntrinsic

[`contained`](lean/TetraStereo/ClosureIntrinsic.lean#L27) · [`forced`](lean/TetraStereo/ClosureIntrinsic.lean#L33) · [`preserved`](lean/TetraStereo/ClosureIntrinsic.lean#L42) · [`permanent_closed`](lean/TetraStereo/ClosureIntrinsic.lean#L45) · [`exchange`](lean/TetraStereo/ClosureIntrinsic.lean#L88) · [`permanent_anti`](lean/TetraStereo/ClosureIntrinsic.lean#L137) · [`fixed_iff`](lean/TetraStereo/ClosureIntrinsic.lean#L140) · [`idempotent`](lean/TetraStereo/ClosureIntrinsic.lean#L167)

## ClosureJoint

[`level`](lean/TetraStereo/ClosureJoint.lean#L19) · [`transform`](lean/TetraStereo/ClosureJoint.lean#L23) · [`weak`](lean/TetraStereo/ClosureJoint.lean#L27) · [`same_orders`](lean/TetraStereo/ClosureJoint.lean#L35) · [`preserve`](lean/TetraStereo/ClosureJoint.lean#L42) · [`middle`](lean/TetraStereo/ClosureJoint.lean#L51) · [`split_preserves`](lean/TetraStereo/ClosureJoint.lean#L55) · [`integer_scores`](lean/TetraStereo/ClosureJoint.lean#L71) · [`late_iff`](lean/TetraStereo/ClosureJoint.lean#L88) · [`fixed_orders`](lean/TetraStereo/ClosureJoint.lean#L95) · [`joint_spectrum`](lean/TetraStereo/ClosureJoint.lean#L104) · [`binary_attainment`](lean/TetraStereo/ClosureJoint.lean#L115)

## ClosureLex

[`priority`](lean/TetraStereo/ClosureLex.lean#L21) · [`lex_obstruct`](lean/TetraStereo/ClosureLex.lean#L58) · [`lexicographic`](lean/TetraStereo/ClosureLex.lean#L75) · [`not_monotone`](lean/TetraStereo/ClosureLex.lean#L89)

## ClosureMark

[`generated_product`](lean/TetraStereo/ClosureMark.lean#L32) · [`unmarked`](lean/TetraStereo/ClosureMark.lean#L42) · [`fits`](lean/TetraStereo/ClosureMark.lean#L66) · [`swapReady`](lean/TetraStereo/ClosureMark.lean#L75) · [`marked_split`](lean/TetraStereo/ClosureMark.lean#L83)

## ClosureMenu

[`hull_ext`](lean/TetraStereo/ClosureMenu.lean#L21) · [`hull_cut`](lean/TetraStereo/ClosureMenu.lean#L24) · [`hull_closed`](lean/TetraStereo/ClosureMenu.lean#L27) · [`menu_closed`](lean/TetraStereo/ClosureMenu.lean#L36) · [`menu_extensions`](lean/TetraStereo/ClosureMenu.lean#L47) · [`menu_poles`](lean/TetraStereo/ClosureMenu.lean#L59) · [`menu_enlarged`](lean/TetraStereo/ClosureMenu.lean#L68) · [`menu_exact`](lean/TetraStereo/ClosureMenu.lean#L80) · [`fits`](lean/TetraStereo/ClosureMenu.lean#L101) · [`no_markers`](lean/TetraStereo/ClosureMenu.lean#L138) · [`markers`](lean/TetraStereo/ClosureMenu.lean#L162)

## ClosureMixed

[`mixed_iff`](lean/TetraStereo/ClosureMixed.lean#L32) · [`strongest`](lean/TetraStereo/ClosureMixed.lean#L59) · [`necessary`](lean/TetraStereo/ClosureMixed.lean#L80) · [`letter_set`](lean/TetraStereo/ClosureMixed.lean#L100) · [`sufficient_mixed`](lean/TetraStereo/ClosureMixed.lean#L127) · [`pareto`](lean/TetraStereo/ClosureMixed.lean#L143) · [`realizes_binary`](lean/TetraStereo/ClosureMixed.lean#L160) · [`fastest`](lean/TetraStereo/ClosureMixed.lean#L181) · [`single`](lean/TetraStereo/ClosureMixed.lean#L219)

## ClosurePeel

[`free`](lean/TetraStereo/ClosurePeel.lean#L33) · [`dead`](lean/TetraStereo/ClosurePeel.lean#L53) · [`progress`](lean/TetraStereo/ClosurePeel.lean#L78)

## ClosurePencil

[`transfer`](lean/TetraStereo/ClosurePencil.lean#L50) · [`extend`](lean/TetraStereo/ClosurePencil.lean#L90) · [`outside`](lean/TetraStereo/ClosurePencil.lean#L98) · [`admissible`](lean/TetraStereo/ClosurePencil.lean#L104) · [`worst_integral`](lean/TetraStereo/ClosurePencil.lean#L137) · [`worst_to_pencil`](lean/TetraStereo/ClosurePencil.lean#L146) · [`pencil_to_any`](lean/TetraStereo/ClosurePencil.lean#L172) · [`robust_iff`](lean/TetraStereo/ClosurePencil.lean#L212) · [`attained`](lean/TetraStereo/ClosurePencil.lean#L222) · [`integral_iff`](lean/TetraStereo/ClosurePencil.lean#L227)

## ClosurePermanence

[`probe`](lean/TetraStereo/ClosurePermanence.lean#L35) · [`through`](lean/TetraStereo/ClosurePermanence.lean#L41) · [`obstruction`](lean/TetraStereo/ClosurePermanence.lean#L48) · [`saturate`](lean/TetraStereo/ClosurePermanence.lean#L90) · [`level`](lean/TetraStereo/ClosurePermanence.lean#L122) · [`high`](lean/TetraStereo/ClosurePermanence.lean#L148) · [`strict`](lean/TetraStereo/ClosurePermanence.lean#L165) · [`coarse`](lean/TetraStereo/ClosurePermanence.lean#L172) · [`refined`](lean/TetraStereo/ClosurePermanence.lean#L181) · [`dominates`](lean/TetraStereo/ClosurePermanence.lean#L197) · [`joint_hidden`](lean/TetraStereo/ClosurePermanence.lean#L218) · [`simultaneous`](lean/TetraStereo/ClosurePermanence.lean#L237)

## ClosurePrice

[`unit`](lean/TetraStereo/ClosurePrice.lean#L26) · [`gap_nonneg`](lean/TetraStereo/ClosurePrice.lean#L35) · [`gap_bound`](lean/TetraStereo/ClosurePrice.lean#L38) · [`recurse`](lean/TetraStereo/ClosurePrice.lean#L48) · [`height_le`](lean/TetraStereo/ClosurePrice.lean#L81) · [`exact_price`](lean/TetraStereo/ClosurePrice.lean#L97)

## ClosureProduct

[`projects`](lean/TetraStereo/ClosureProduct.lean#L31) · [`inputs_closed`](lean/TetraStereo/ClosureProduct.lean#L43) · [`refine`](lean/TetraStereo/ClosureProduct.lean#L54) · [`synchronize`](lean/TetraStereo/ClosureProduct.lean#L66) · [`escape`](lean/TetraStereo/ClosureProduct.lean#L84)

## ClosureRate

[`start`](lean/TetraStereo/ClosureRate.lean#L29) · [`regroup`](lean/TetraStereo/ClosureRate.lean#L62) · [`lower_margin`](lean/TetraStereo/ClosureRate.lean#L95) · [`auxiliary`](lean/TetraStereo/ClosureRate.lean#L111) · [`add_layer`](lean/TetraStereo/ClosureRate.lean#L133) · [`prescribe`](lean/TetraStereo/ClosureRate.lean#L179) · [`all_orders`](lean/TetraStereo/ClosureRate.lean#L191)

## ClosureReading

[`pull_closed`](lean/TetraStereo/ClosureReading.lean#L22) · [`pull_model`](lean/TetraStereo/ClosureReading.lean#L35) · [`descend`](lean/TetraStereo/ClosureReading.lean#L48) · [`pull_win`](lean/TetraStereo/ClosureReading.lean#L71) · [`pull_spectrum`](lean/TetraStereo/ClosureReading.lean#L85) · [`fill`](lean/TetraStereo/ClosureReading.lean#L102) · [`onto`](lean/TetraStereo/ClosureReading.lean#L106) · [`rival_image`](lean/TetraStereo/ClosureReading.lean#L112) · [`common`](lean/TetraStereo/ClosureReading.lean#L134) · [`two_types`](lean/TetraStereo/ClosureReading.lean#L153)

## ClosureRigidity

[`victory_needs`](lean/TetraStereo/ClosureRigidity.lean#L28) · [`victory_iff`](lean/TetraStereo/ClosureRigidity.lean#L40) · [`rigid_of_coat`](lean/TetraStereo/ClosureRigidity.lean#L59) · [`rigid_singleton`](lean/TetraStereo/ClosureRigidity.lean#L63) · [`failure_not_rigid`](lean/TetraStereo/ClosureRigidity.lean#L87) · [`split_failure`](lean/TetraStereo/ClosureRigidity.lean#L91)

## ClosureRounds

[`inside`](lean/TetraStereo/ClosureRounds.lean#L25) · [`impossible`](lean/TetraStereo/ClosureRounds.lean#L31) · [`useful`](lean/TetraStereo/ClosureRounds.lean#L53) · [`layer`](lean/TetraStereo/ClosureRounds.lean#L89) · [`terminate_joint`](lean/TetraStereo/ClosureRounds.lean#L121) · [`terminate`](lean/TetraStereo/ClosureRounds.lean#L162)

## ClosureSample

[`close`](lean/TetraStereo/ClosureSample.lean#L23) · [`fs_count`](lean/TetraStereo/ClosureSample.lean#L48) · [`uses_finite`](lean/TetraStereo/ClosureSample.lean#L67) · [`need_finite`](lean/TetraStereo/ClosureSample.lean#L70) · [`used`](lean/TetraStereo/ClosureSample.lean#L74) · [`small_deck`](lean/TetraStereo/ClosureSample.lean#L82) · [`local_count`](lean/TetraStereo/ClosureSample.lean#L85) · [`fixes`](lean/TetraStereo/ClosureSample.lean#L112) · [`select`](lean/TetraStereo/ClosureSample.lean#L118) · [`complete`](lean/TetraStereo/ClosureSample.lean#L131)

## ClosureSchedule

[`reset_exists`](lean/TetraStereo/ClosureSchedule.lean#L30) · [`stable`](lean/TetraStereo/ClosureSchedule.lean#L41) · [`recurrence`](lean/TetraStereo/ClosureSchedule.lean#L58) · [`lower`](lean/TetraStereo/ClosureSchedule.lean#L69) · [`score_eq`](lean/TetraStereo/ClosureSchedule.lean#L91) · [`no_active`](lean/TetraStereo/ClosureSchedule.lean#L95) · [`upper_gain`](lean/TetraStereo/ClosureSchedule.lean#L105) · [`window`](lean/TetraStereo/ClosureSchedule.lean#L120) · [`active`](lean/TetraStereo/ClosureSchedule.lean#L137) · [`length_general`](lean/TetraStereo/ClosureSchedule.lean#L154) · [`attain_general`](lean/TetraStereo/ClosureSchedule.lean#L192) · [`length_bound`](lean/TetraStereo/ClosureSchedule.lean#L212) · [`attainable`](lean/TetraStereo/ClosureSchedule.lean#L217) · [`programmed`](lean/TetraStereo/ClosureSchedule.lean#L222)

## ClosureShadow

[`shadow_closed`](lean/TetraStereo/ClosureShadow.lean#L21) · [`generated_shadow`](lean/TetraStereo/ClosureShadow.lean#L30) · [`ct_trials`](lean/TetraStereo/ClosureShadow.lean#L60) · [`coat_shadow`](lean/TetraStereo/ClosureShadow.lean#L68) · [`split_shadow`](lean/TetraStereo/ClosureShadow.lean#L95)

## ClosureSpectrum

[`normalized`](lean/TetraStereo/ClosureSpectrum.lean#L23) · [`word`](lean/TetraStereo/ClosureSpectrum.lean#L42) · [`initial`](lean/TetraStereo/ClosureSpectrum.lean#L51) · [`closed`](lean/TetraStereo/ClosureSpectrum.lean#L80) · [`base_bound`](lean/TetraStereo/ClosureSpectrum.lean#L85) · [`initial_all`](lean/TetraStereo/ClosureSpectrum.lean#L88) · [`leader`](lean/TetraStereo/ClosureSpectrum.lean#L97) · [`inference`](lean/TetraStereo/ClosureSpectrum.lean#L104) · [`chosen_gt`](lean/TetraStereo/ClosureSpectrum.lean#L118) · [`top`](lean/TetraStereo/ClosureSpectrum.lean#L122) · [`has_peak`](lean/TetraStereo/ClosureSpectrum.lean#L137) · [`two`](lean/TetraStereo/ClosureSpectrum.lean#L151) · [`necessary`](lean/TetraStereo/ClosureSpectrum.lean#L173) · [`finite_release`](lean/TetraStereo/ClosureSpectrum.lean#L186)

## ClosureTables

[`reverse`](lean/TetraStereo/ClosureTables.lean#L21) · [`linear`](lean/TetraStereo/ClosureTables.lean#L85) · [`simplicial`](lean/TetraStereo/ClosureTables.lean#L99) · [`two_in_group`](lean/TetraStereo/ClosureTables.lean#L103) · [`quadratic`](lean/TetraStereo/ClosureTables.lean#L117) · [`count_bound`](lean/TetraStereo/ClosureTables.lean#L136) · [`general_count`](lean/TetraStereo/ClosureTables.lean#L146) · [`truncated_hard`](lean/TetraStereo/ClosureTables.lean#L164) · [`padding`](lean/TetraStereo/ClosureTables.lean#L196) · [`lower_bound`](lean/TetraStereo/ClosureTables.lean#L225) · [`sharp_order`](lean/TetraStereo/ClosureTables.lean#L240)

## ClosureThreshold

[`rounding`](lean/TetraStereo/ClosureThreshold.lean#L27) · [`integral_positive`](lean/TetraStereo/ClosureThreshold.lean#L48) · [`obstruct`](lean/TetraStereo/ClosureThreshold.lean#L71) · [`gap_lower`](lean/TetraStereo/ClosureThreshold.lean#L83) · [`gap_upper`](lean/TetraStereo/ClosureThreshold.lean#L113) · [`all_rivals_threshold`](lean/TetraStereo/ClosureThreshold.lean#L151)

## Construction

[`restore_unchanged`](lean/TetraStereo/Construction.lean#L31) · [`frame_head`](lean/TetraStereo/Construction.lean#L34) · [`frame_step`](lean/TetraStereo/Construction.lean#L41) · [`restore_mulVec`](lean/TetraStereo/Construction.lean#L46) · [`restore_conjugates`](lean/TetraStereo/Construction.lean#L54) · [`inv_cast`](lean/TetraStereo/Construction.lean#L74) · [`obs_cast`](lean/TetraStereo/Construction.lean#L81) · [`product_cast`](lean/TetraStereo/Construction.lean#L87) · [`start_cast`](lean/TetraStereo/Construction.lean#L91) · [`frame_cast`](lean/TetraStereo/Construction.lean#L98) · [`restore_cast`](lean/TetraStereo/Construction.lean#L106) · [`impose_mask`](lean/TetraStereo/Construction.lean#L126) · [`impose_fixed`](lean/TetraStereo/Construction.lean#L130) · [`impose_cast`](lean/TetraStereo/Construction.lean#L136) · [`restore_mask`](lean/TetraStereo/Construction.lean#L140) · [`obs_cont`](lean/TetraStereo/Construction.lean#L144) · [`impose_cont`](lean/TetraStereo/Construction.lean#L147) · [`frame_cont`](lean/TetraStereo/Construction.lean#L153) · [`dense_cast`](lean/TetraStereo/Construction.lean#L168) · [`frame_det`](lean/TetraStereo/Construction.lean#L173) · [`rational_frame`](lean/TetraStereo/Construction.lean#L198) · [`mask_entries`](lean/TetraStereo/Construction.lean#L226) · [`mask_zero_iff`](lean/TetraStereo/Construction.lean#L229) · [`masked_zero`](lean/TetraStereo/Construction.lean#L232) · [`mask_row`](lean/TetraStereo/Construction.lean#L243) · [`unrow_mask`](lean/TetraStereo/Construction.lean#L254) · [`mask_unrow`](lean/TetraStereo/Construction.lean#L261) · [`open_eligible`](lean/TetraStereo/Construction.lean#L271) · [`approx_equalizers`](lean/TetraStereo/Construction.lean#L281)

## ConstructionAffine

[`affine_displacement`](lean/TetraStereo/ConstructionAffine.lean#L11) · [`affine_exclusion`](lean/TetraStereo/ConstructionAffine.lean#L24)

## ConstructionApprox

[`denseAux`](lean/TetraStereo/ConstructionApprox.lean#L14) · [`decode_cast`](lean/TetraStereo/ConstructionApprox.lean#L23) · [`decode_cont`](lean/TetraStereo/ConstructionApprox.lean#L29) · [`restore_legal`](lean/TetraStereo/ConstructionApprox.lean#L34) · [`transfer`](lean/TetraStereo/ConstructionApprox.lean#L45) · [`companion_cast`](lean/TetraStereo/ConstructionApprox.lean#L104) · [`augmented_density`](lean/TetraStereo/ConstructionApprox.lean#L110)

## ConstructionAssignment

[`monic_expansion`](lean/TetraStereo/ConstructionAssignment.lean#L14) · [`node_real`](lean/TetraStereo/ConstructionAssignment.lean#L23) · [`node_eval`](lean/TetraStereo/ConstructionAssignment.lean#L32) · [`closing_balanced`](lean/TetraStereo/ConstructionAssignment.lean#L46) · [`closing_nodes`](lean/TetraStereo/ConstructionAssignment.lean#L56) · [`assigned_balanced`](lean/TetraStereo/ConstructionAssignment.lean#L72) · [`assigned_spectrum`](lean/TetraStereo/ConstructionAssignment.lean#L81) · [`geo_nonzero`](lean/TetraStereo/ConstructionAssignment.lean#L96) · [`balanced_spectrum`](lean/TetraStereo/ConstructionAssignment.lean#L106)

## ConstructionCubic

[`fast_row`](lean/TetraStereo/ConstructionCubic.lean#L19) · [`fast_cross`](lean/TetraStereo/ConstructionCubic.lean#L30) · [`distinct_rows`](lean/TetraStereo/ConstructionCubic.lean#L42) · [`concentrated`](lean/TetraStereo/ConstructionCubic.lean#L52) · [`inverse_support`](lean/TetraStereo/ConstructionCubic.lean#L78) · [`cubic_single`](lean/TetraStereo/ConstructionCubic.lean#L97) · [`single_bound`](lean/TetraStereo/ConstructionCubic.lean#L128) · [`cubic_lower`](lean/TetraStereo/ConstructionCubic.lean#L176)

## ConstructionDegree

[`padded_minpoly`](lean/TetraStereo/ConstructionDegree.lean#L10) · [`exists_degree_masked`](lean/TetraStereo/ConstructionDegree.lean#L33)

## ConstructionDense

[`expose_cont`](lean/TetraStereo/ConstructionDense.lean#L18) · [`force_sum`](lean/TetraStereo/ConstructionDense.lean#L29) · [`vanish_cont`](lean/TetraStereo/ConstructionDense.lean#L38) · [`erase_term`](lean/TetraStereo/ConstructionDense.lean#L47) · [`exact_law`](lean/TetraStereo/ConstructionDense.lean#L95) · [`dense_law`](lean/TetraStereo/ConstructionDense.lean#L141)

## ConstructionExact

[`physical_sum`](lean/TetraStereo/ConstructionExact.lean#L9) · [`contrasting_sum`](lean/TetraStereo/ConstructionExact.lean#L13) · [`real_entry`](lean/TetraStereo/ConstructionExact.lean#L26) · [`equal_real`](lean/TetraStereo/ConstructionExact.lean#L30) · [`prescribed_real`](lean/TetraStereo/ConstructionExact.lean#L60)

## ConstructionExtra

[`shear_mul`](lean/TetraStereo/ConstructionExtra.lean#L14) · [`shear_cancel`](lean/TetraStereo/ConstructionExtra.lean#L19) · [`extra_binary`](lean/TetraStereo/ConstructionExtra.lean#L30) · [`shear_cast`](lean/TetraStereo/ConstructionExtra.lean#L37) · [`pattern_cast`](lean/TetraStereo/ConstructionExtra.lean#L42) · [`pattern_unit`](lean/TetraStereo/ConstructionExtra.lean#L52) · [`extraK_zero`](lean/TetraStereo/ConstructionExtra.lean#L89) · [`extraLift_head`](lean/TetraStereo/ConstructionExtra.lean#L97) · [`pattern_lift`](lean/TetraStereo/ConstructionExtra.lean#L106) · [`direction_zero`](lean/TetraStereo/ConstructionExtra.lean#L120) · [`continuous_extraLift`](lean/TetraStereo/ConstructionExtra.lean#L125) · [`continuous_direction`](lean/TetraStereo/ConstructionExtra.lean#L133) · [`continuous_extraK`](lean/TetraStereo/ConstructionExtra.lean#L138) · [`rowTrial_k`](lean/TetraStereo/ConstructionExtra.lean#L145) · [`rowTrial_cont`](lean/TetraStereo/ConstructionExtra.lean#L149) · [`rowTrial_diag`](lean/TetraStereo/ConstructionExtra.lean#L157) · [`rowTrial_corner`](lean/TetraStereo/ConstructionExtra.lean#L170) · [`extraK_det`](lean/TetraStereo/ConstructionExtra.lean#L179) · [`extraK_col`](lean/TetraStereo/ConstructionExtra.lean#L188) · [`extra_near`](lean/TetraStereo/ConstructionExtra.lean#L193)

## ConstructionFeedback

[`nearby_zero`](lean/TetraStereo/ConstructionFeedback.lean#L9) · [`orbit_cont`](lean/TetraStereo/ConstructionFeedback.lean#L47) · [`orbit_eq`](lean/TetraStereo/ConstructionFeedback.lean#L53) · [`orbit_trace`](lean/TetraStereo/ConstructionFeedback.lean#L60) · [`corrected_rows`](lean/TetraStereo/ConstructionFeedback.lean#L67) · [`corrected_corner`](lean/TetraStereo/ConstructionFeedback.lean#L75) · [`feedback_near`](lean/TetraStereo/ConstructionFeedback.lean#L92)

## ConstructionFinal

[`exists_masked`](lean/TetraStereo/ConstructionFinal.lean#L13)

## ConstructionGame

[`local_eq`](lean/TetraStereo/ConstructionGame.lean#L18) · [`local_entry`](lean/TetraStereo/ConstructionGame.lean#L23) · [`local_equalizers`](lean/TetraStereo/ConstructionGame.lean#L37) · [`local_wait`](lean/TetraStereo/ConstructionGame.lean#L60) · [`local_wait'`](lean/TetraStereo/ConstructionGame.lean#L78) · [`prescribed_game`](lean/TetraStereo/ConstructionGame.lean#L91) · [`small_law`](lean/TetraStereo/ConstructionGame.lean#L109) · [`localized_game`](lean/TetraStereo/ConstructionGame.lean#L125)

## ConstructionLaw

[`contrast_mul`](lean/TetraStereo/ConstructionLaw.lean#L22) · [`mask_pos`](lean/TetraStereo/ConstructionLaw.lean#L30) · [`mask_pos'`](lean/TetraStereo/ConstructionLaw.lean#L38) · [`mask_dot_pos`](lean/TetraStereo/ConstructionLaw.lean#L41) · [`bottom_nonzero`](lean/TetraStereo/ConstructionLaw.lean#L45) · [`centered_left`](lean/TetraStereo/ConstructionLaw.lean#L52) · [`full_tail`](lean/TetraStereo/ConstructionLaw.lean#L62) · [`inverse_reduced`](lean/TetraStereo/ConstructionLaw.lean#L75) · [`lift_head`](lean/TetraStereo/ConstructionLaw.lean#L100) · [`rigid_stair`](lean/TetraStereo/ConstructionLaw.lean#L123) · [`rigid_diagonal`](lean/TetraStereo/ConstructionLaw.lean#L128) · [`defect_decomp`](lean/TetraStereo/ConstructionLaw.lean#L139) · [`near_visible`](lean/TetraStereo/ConstructionLaw.lean#L155) · [`law_right`](lean/TetraStereo/ConstructionLaw.lean#L192) · [`law_expansion`](lean/TetraStereo/ConstructionLaw.lean#L198) · [`law_left`](lean/TetraStereo/ConstructionLaw.lean#L205) · [`law_realRoot`](lean/TetraStereo/ConstructionLaw.lean#L211) · [`law_lifted`](lean/TetraStereo/ConstructionLaw.lean#L218) · [`near_law`](lean/TetraStereo/ConstructionLaw.lean#L241)

## ConstructionLower

[`eligible_rapid`](lean/TetraStereo/ConstructionLower.lean#L14) · [`boundary_bound`](lean/TetraStereo/ConstructionLower.lean#L18) · [`boundary_gap`](lean/TetraStereo/ConstructionLower.lean#L45) · [`lower`](lean/TetraStereo/ConstructionLower.lean#L61) · [`fixed_size_rate`](lean/TetraStereo/ConstructionLower.lean#L103) · [`all_weights`](lean/TetraStereo/ConstructionLower.lean#L130) · [`arbitrary_mask_lower`](lean/TetraStereo/ConstructionLower.lean#L141)

## ConstructionMask

[`full_degree_rows`](lean/TetraStereo/ConstructionMask.lean#L12) · [`unit_rows`](lean/TetraStereo/ConstructionMask.lean#L28) · [`full_degree_unit`](lean/TetraStereo/ConstructionMask.lean#L46) · [`full_degree_lower`](lean/TetraStereo/ConstructionMask.lean#L53) · [`independent_law`](lean/TetraStereo/ConstructionMask.lean#L67) · [`independent_both`](lean/TetraStereo/ConstructionMask.lean#L84)

## ConstructionModel

[`extra_legal`](lean/TetraStereo/ConstructionModel.lean#L10) · [`extra_base`](lean/TetraStereo/ConstructionModel.lean#L27) · [`extra_good`](lean/TetraStereo/ConstructionModel.lean#L52) · [`extra_bounded`](lean/TetraStereo/ConstructionModel.lean#L78)

## ConstructionOpen

[`mul_cast`](lean/TetraStereo/ConstructionOpen.lean#L13) · [`cast_mask`](lean/TetraStereo/ConstructionOpen.lean#L17) · [`unit_mask`](lean/TetraStereo/ConstructionOpen.lean#L21) · [`project_fixed`](lean/TetraStereo/ConstructionOpen.lean#L28) · [`project_cast`](lean/TetraStereo/ConstructionOpen.lean#L34) · [`rational_any`](lean/TetraStereo/ConstructionOpen.lean#L37) · [`approx_any`](lean/TetraStereo/ConstructionOpen.lean#L86)

## ConstructionPhysical

[`pack_unlift`](lean/TetraStereo/ConstructionPhysical.lean#L26) · [`unlift_pack`](lean/TetraStereo/ConstructionPhysical.lean#L32) · [`reward_cast`](lean/TetraStereo/ConstructionPhysical.lean#L42) · [`transform_compiled`](lean/TetraStereo/ConstructionPhysical.lean#L50) · [`point_support`](lean/TetraStereo/ConstructionPhysical.lean#L57)

## ConstructionPrescribed

[`close_law`](lean/TetraStereo/ConstructionPrescribed.lean#L10) · [`row_cont`](lean/TetraStereo/ConstructionPrescribed.lean#L23) · [`prescribed`](lean/TetraStereo/ConstructionPrescribed.lean#L30)

## ConstructionQuadratic

[`rational_approach`](lean/TetraStereo/ConstructionQuadratic.lean#L11) · [`quadratic_data`](lean/TetraStereo/ConstructionQuadratic.lean#L25) · [`symmetric_rapid`](lean/TetraStereo/ConstructionQuadratic.lean#L50) · [`rational_formula`](lean/TetraStereo/ConstructionQuadratic.lean#L71) · [`centered_equalizes`](lean/TetraStereo/ConstructionQuadratic.lean#L99) · [`centered_bound`](lean/TetraStereo/ConstructionQuadratic.lean#L110) · [`bounded_quadratic`](lean/TetraStereo/ConstructionQuadratic.lean#L135)

## ConstructionRate

[`continuous_node`](lean/TetraStereo/ConstructionRate.lean#L13) · [`continuous_assigned`](lean/TetraStereo/ConstructionRate.lean#L31) · [`weight_eq`](lean/TetraStereo/ConstructionRate.lean#L44) · [`assigned_scale`](lean/TetraStereo/ConstructionRate.lean#L62) · [`scaled_eq`](lean/TetraStereo/ConstructionRate.lean#L71) · [`cutoff_pos`](lean/TetraStereo/ConstructionRate.lean#L81) · [`cutoff_small`](lean/TetraStereo/ConstructionRate.lean#L83) · [`scaled_cont`](lean/TetraStereo/ConstructionRate.lean#L91) · [`scaled_bound`](lean/TetraStereo/ConstructionRate.lean#L145) · [`residual_near`](lean/TetraStereo/ConstructionRate.lean#L164)

## ConstructionReal

[`beta_small`](lean/TetraStereo/ConstructionReal.lean#L25) · [`left_sum`](lean/TetraStereo/ConstructionReal.lean#L35) · [`right_sum`](lean/TetraStereo/ConstructionReal.lean#L37) · [`left_eligible`](lean/TetraStereo/ConstructionReal.lean#L40) · [`right_eligible`](lean/TetraStereo/ConstructionReal.lean#L49) · [`lift_product`](lean/TetraStereo/ConstructionReal.lean#L60) · [`lifted_right`](lean/TetraStereo/ConstructionReal.lean#L77) · [`lifted_left`](lean/TetraStereo/ConstructionReal.lean#L88) · [`lifted_mask`](lean/TetraStereo/ConstructionReal.lean#L108) · [`visible_alpha`](lean/TetraStereo/ConstructionReal.lean#L131) · [`visible_lift`](lean/TetraStereo/ConstructionReal.lean#L138)

## ConstructionRoots

[`overC_aeval`](lean/TetraStereo/ConstructionRoots.lean#L15) · [`eval_conj`](lean/TetraStereo/ConstructionRoots.lean#L18) · [`eval_real`](lean/TetraStereo/ConstructionRoots.lean#L22) · [`root_recurrence`](lean/TetraStereo/ConstructionRoots.lean#L26) · [`real_trace`](lean/TetraStereo/ConstructionRoots.lean#L36) · [`sum_roots_real`](lean/TetraStereo/ConstructionRoots.lean#L48) · [`root_data`](lean/TetraStereo/ConstructionRoots.lean#L61)

## ConstructionScalar

[`residual_small`](lean/TetraStereo/ConstructionScalar.lean#L18) · [`residual_cont`](lean/TetraStereo/ConstructionScalar.lean#L23) · [`nodes_small`](lean/TetraStereo/ConstructionScalar.lean#L30) · [`locate_residual`](lean/TetraStereo/ConstructionScalar.lean#L49) · [`assignment_parameters`](lean/TetraStereo/ConstructionScalar.lean#L81)

## ConstructionSpectrum

[`eigen_power`](lean/TetraStereo/ConstructionSpectrum.lean#L11) · [`observation_det`](lean/TetraStereo/ConstructionSpectrum.lean#L18) · [`eigen_relation`](lean/TetraStereo/ConstructionSpectrum.lean#L32) · [`companion_step`](lean/TetraStereo/ConstructionSpectrum.lean#L54) · [`recurrence_frame`](lean/TetraStereo/ConstructionSpectrum.lean#L57) · [`real_spectral_model`](lean/TetraStereo/ConstructionSpectrum.lean#L73)

## ConstructionStair

[`stair_observable`](lean/TetraStereo/ConstructionStair.lean#L14) · [`stair_restore`](lean/TetraStereo/ConstructionStair.lean#L43) · [`restore_fixed`](lean/TetraStereo/ConstructionStair.lean#L51) · [`seed_stair`](lean/TetraStereo/ConstructionStair.lean#L89) · [`seed_trace`](lean/TetraStereo/ConstructionStair.lean#L97) · [`trial_zero`](lean/TetraStereo/ConstructionStair.lean#L104) · [`trial_trace`](lean/TetraStereo/ConstructionStair.lean#L107) · [`trial_head`](lean/TetraStereo/ConstructionStair.lean#L113)

## ConstructionThreshold

[`enumerated_sum`](lean/TetraStereo/ConstructionThreshold.lean#L12) · [`shift_power`](lean/TetraStereo/ConstructionThreshold.lean#L31) · [`shift_trace`](lean/TetraStereo/ConstructionThreshold.lean#L39) · [`shift_exclusion`](lean/TetraStereo/ConstructionThreshold.lean#L51) · [`pattern_zero`](lean/TetraStereo/ConstructionThreshold.lean#L80) · [`one_more_rapid`](lean/TetraStereo/ConstructionThreshold.lean#L92) · [`threshold_upper`](lean/TetraStereo/ConstructionThreshold.lean#L117)

## ConstructionTrace

[`full_charpoly`](lean/TetraStereo/ConstructionTrace.lean#L12) · [`gap_ne`](lean/TetraStereo/ConstructionTrace.lean#L28) · [`gap_eq`](lean/TetraStereo/ConstructionTrace.lean#L37) · [`mask_transpose`](lean/TetraStereo/ConstructionTrace.lean#L55) · [`mask_trace`](lean/TetraStereo/ConstructionTrace.lean#L58)

## ConstructionUpper

[`open_window`](lean/TetraStereo/ConstructionUpper.lean#L13) · [`balanced_window`](lean/TetraStereo/ConstructionUpper.lean#L22) · [`spectral_window`](lean/TetraStereo/ConstructionUpper.lean#L88) · [`upper`](lean/TetraStereo/ConstructionUpper.lean#L116)

## ConstructionVisibility

[`stair_relations`](lean/TetraStereo/ConstructionVisibility.lean#L10) · [`stair_visibility`](lean/TetraStereo/ConstructionVisibility.lean#L43) · [`dual_eigenvector`](lean/TetraStereo/ConstructionVisibility.lean#L82) · [`visible_of_obs`](lean/TetraStereo/ConstructionVisibility.lean#L115) · [`extraTable_cont`](lean/TetraStereo/ConstructionVisibility.lean#L136) · [`extra_right`](lean/TetraStereo/ConstructionVisibility.lean#L141) · [`extra_left`](lean/TetraStereo/ConstructionVisibility.lean#L147) · [`extra_realRoot`](lean/TetraStereo/ConstructionVisibility.lean#L154) · [`extra_lifted`](lean/TetraStereo/ConstructionVisibility.lean#L161)

## ContrastAll

[`contrast_all`](lean/TetraStereo/ContrastAll.lean#L9)

## ContrastBlock

[`split_det`](lean/TetraStereo/ContrastBlock.lean#L18) · [`bound_pull`](lean/TetraStereo/ContrastBlock.lean#L37) · [`bound_entries`](lean/TetraStereo/ContrastBlock.lean#L55) · [`core_eq`](lean/TetraStereo/ContrastBlock.lean#L61) · [`split_small`](lean/TetraStereo/ContrastBlock.lean#L70) · [`output_size`](lean/TetraStereo/ContrastBlock.lean#L83)

## ContrastEstimate

[`contrast_estimate`](lean/TetraStereo/ContrastEstimate.lean#L13)

## ContrastGrowth

[`one_side`](lean/TetraStereo/ContrastGrowth.lean#L16) · [`contrast_cost`](lean/TetraStereo/ContrastGrowth.lean#L56) · [`denominator`](lean/TetraStereo/ContrastGrowth.lean#L82)

## ContrastPoly

[`pencil_abs_det`](lean/TetraStereo/ContrastPoly.lean#L13) · [`root_slope`](lean/TetraStereo/ContrastPoly.lean#L40) · [`contrast_poly`](lean/TetraStereo/ContrastPoly.lean#L58)

## CostClone

[`count_column`](lean/TetraStereo/CostClone.lean#L24) · [`count_row`](lean/TetraStereo/CostClone.lean#L32) · [`clone_dual`](lean/TetraStereo/CostClone.lean#L38) · [`clone_primal`](lean/TetraStereo/CostClone.lean#L54)

## CostCompose

[`Plan.prepend`](lean/TetraStereo/CostCompose.lean#L18) · [`rational_pair`](lean/TetraStereo/CostCompose.lean#L46) · [`plans`](lean/TetraStereo/CostCompose.lean#L56)

## CostCopy

[`copy_words`](lean/TetraStereo/CostCopy.lean#L19) · [`marked`](lean/TetraStereo/CostCopy.lean#L55) · [`position_sum`](lean/TetraStereo/CostCopy.lean#L72)

## CostDual

[`select_lower`](lean/TetraStereo/CostDual.lean#L23) · [`Dual.couple`](lean/TetraStereo/CostDual.lean#L35)

## CostLimit

[`budget.mono`](lean/TetraStereo/CostLimit.lean#L19) · [`Dual.bound`](lean/TetraStereo/CostLimit.lean#L27) · [`Primal.bound`](lean/TetraStereo/CostLimit.lean#L44) · [`threshold`](lean/TetraStereo/CostLimit.lean#L50) · [`limit`](lean/TetraStereo/CostLimit.lean#L69)

## CostLine

[`resonant_line`](lean/TetraStereo/CostLine.lean#L16) · [`dense_line`](lean/TetraStereo/CostLine.lean#L33)

## CostPencil

[`field_eq`](lean/TetraStereo/CostPencil.lean#L26) · [`ratio_algebraic`](lean/TetraStereo/CostPencil.lean#L36) · [`pencil_law`](lean/TetraStereo/CostPencil.lean#L43) · [`simple_plan`](lean/TetraStereo/CostPencil.lean#L67)

## CostPerturb

[`Law.flip`](lean/TetraStereo/CostPerturb.lean#L39) · [`Law.solve`](lean/TetraStereo/CostPerturb.lean#L51) · [`Law.shift`](lean/TetraStereo/CostPerturb.lean#L79) · [`Law.dual`](lean/TetraStereo/CostPerturb.lean#L89)

## CostPrimal

[`select_upper`](lean/TetraStereo/CostPrimal.lean#L17) · [`step_size`](lean/TetraStereo/CostPrimal.lean#L28) · [`Primal.couple`](lean/TetraStereo/CostPrimal.lean#L40)

## CostRealization

[`signed_realization`](lean/TetraStereo/CostRealization.lean#L27) · [`Plan.realized`](lean/TetraStereo/CostRealization.lean#L49) · [`prescription`](lean/TetraStereo/CostRealization.lean#L59) · [`field_spectrum`](lean/TetraStereo/CostRealization.lean#L75)

## CostRound

[`weight_pos`](lean/TetraStereo/CostRound.lean#L18) · [`fit`](lean/TetraStereo/CostRound.lean#L20) · [`integer_fit`](lean/TetraStereo/CostRound.lean#L33) · [`small_scale`](lean/TetraStereo/CostRound.lean#L54) · [`Law.primal`](lean/TetraStereo/CostRound.lean#L61)

## CountPlan

[`denominator_words`](lean/TetraStereo/CountPlan.lean#L18) · [`prime_words`](lean/TetraStereo/CountPlan.lean#L69)

## CountSeed

[`win_card`](lean/TetraStereo/CountSeed.lean#L35) · [`lose_card`](lean/TetraStereo/CountSeed.lean#L38) · [`win_val`](lean/TetraStereo/CountSeed.lean#L41) · [`lose_val`](lean/TetraStereo/CountSeed.lean#L47) · [`tag_val`](lean/TetraStereo/CountSeed.lean#L56) · [`nonzero`](lean/TetraStereo/CountSeed.lean#L60) · [`extend`](lean/TetraStereo/CountSeed.lean#L84)

## CountWords

[`separated_words_of_size`](lean/TetraStereo/CountWords.lean#L19) · [`separated_words`](lean/TetraStereo/CountWords.lean#L69)

## DepthBounds

[`covers`](lean/TetraStereo/DepthBounds.lean#L27) · [`point`](lean/TetraStereo/DepthBounds.lean#L34) · [`mass`](lean/TetraStereo/DepthBounds.lean#L54) · [`universal_lower`](lean/TetraStereo/DepthBounds.lean#L73) · [`stuck`](lean/TetraStereo/DepthBounds.lean#L96) · [`cover_layer`](lean/TetraStereo/DepthBounds.lean#L108) · [`universal_upper`](lean/TetraStereo/DepthBounds.lean#L132) · [`profile_iff`](lean/TetraStereo/DepthBounds.lean#L165) · [`bounds`](lean/TetraStereo/DepthBounds.lean#L177) · [`exponent`](lean/TetraStereo/DepthBounds.lean#L187)

## DepthClosure

[`exact`](lean/TetraStereo/DepthClosure.lean#L22) · [`release_profile`](lean/TetraStereo/DepthClosure.lean#L41) · [`degree`](lean/TetraStereo/DepthClosure.lean#L48)

## DepthProfile

[`sub`](lean/TetraStereo/DepthProfile.lean#L28) · [`witness`](lean/TetraStereo/DepthProfile.lean#L29) · [`card`](lean/TetraStereo/DepthProfile.lean#L41) · [`dichotomy`](lean/TetraStereo/DepthProfile.lean#L50) · [`cap_product`](lean/TetraStereo/DepthProfile.lean#L69) · [`cap_global`](lean/TetraStereo/DepthProfile.lean#L76) · [`drops`](lean/TetraStereo/DepthProfile.lean#L106) · [`contraction`](lean/TetraStereo/DepthProfile.lean#L111) · [`power_lower`](lean/TetraStereo/DepthProfile.lean#L124) · [`power_upper`](lean/TetraStereo/DepthProfile.lean#L144)

## DigitsBox

[`encode`](lean/TetraStereo/DigitsBox.lean#L21) · [`value_word`](lean/TetraStereo/DigitsBox.lean#L55) · [`cost_word`](lean/TetraStereo/DigitsBox.lean#L72)

## DigitsCarry

[`plus`](lean/TetraStereo/DigitsCarry.lean#L26) · [`neg`](lean/TetraStereo/DigitsCarry.lean#L44) · [`diff`](lean/TetraStereo/DigitsCarry.lean#L53) · [`shift`](lean/TetraStereo/DigitsCarry.lean#L56) · [`digit`](lean/TetraStereo/DigitsCarry.lean#L59) · [`sum`](lean/TetraStereo/DigitsCarry.lean#L62) · [`test`](lean/TetraStereo/DigitsCarry.lean#L68)

## DigitsDegree

[`step_inf`](lean/TetraStereo/DigitsDegree.lean#L14) · [`Quasi.line`](lean/TetraStereo/DigitsDegree.lean#L19) · [`necessary`](lean/TetraStereo/DigitsDegree.lean#L26) · [`order`](lean/TetraStereo/DigitsDegree.lean#L38)

## DigitsLeading

[`Exact.le`](lean/TetraStereo/DigitsLeading.lean#L15) · [`norm_limit`](lean/TetraStereo/DigitsLeading.lean#L24) · [`scaled_limit`](lean/TetraStereo/DigitsLeading.lean#L29) · [`common`](lean/TetraStereo/DigitsLeading.lean#L51)

## DigitsLimit

[`tighten`](lean/TetraStereo/DigitsLimit.lean#L17) · [`price_exists`](lean/TetraStereo/DigitsLimit.lean#L26) · [`RealPrice.mono`](lean/TetraStereo/DigitsLimit.lean#L37) · [`progression`](lean/TetraStereo/DigitsLimit.lean#L40)

## DigitsOptimal

[`contest`](lean/TetraStereo/DigitsOptimal.lean#L18) · [`Word.move`](lean/TetraStereo/DigitsOptimal.lean#L61) · [`optimal`](lean/TetraStereo/DigitsOptimal.lean#L74)

## DigitsPolynomial

[`along_eval`](lean/TetraStereo/DigitsPolynomial.lean#L20) · [`stride`](lean/TetraStereo/DigitsPolynomial.lean#L36) · [`quasipolynomial`](lean/TetraStereo/DigitsPolynomial.lean#L54)

## DigitsPrices

[`admits`](lean/TetraStereo/DigitsPrices.lean#L16) · [`feasible`](lean/TetraStereo/DigitsPrices.lean#L29) · [`best_iff`](lean/TetraStereo/DigitsPrices.lean#L33) · [`window`](lean/TetraStereo/DigitsPrices.lean#L55)

## DigitsRay

[`linear_rays`](lean/TetraStereo/DigitsRay.lean#L14) · [`Rays.union`](lean/TetraStereo/DigitsRay.lean#L30) · [`rays`](lean/TetraStereo/DigitsRay.lean#L40)

## DigitsSemi

[`both`](lean/TetraStereo/DigitsSemi.lean#L17) · [`either`](lean/TetraStereo/DigitsSemi.lean#L19) · [`remove`](lean/TetraStereo/DigitsSemi.lean#L21) · [`change`](lean/TetraStereo/DigitsSemi.lean#L23) · [`all`](lean/TetraStereo/DigitsSemi.lean#L24) · [`any`](lean/TetraStereo/DigitsSemi.lean#L29) · [`exists_right`](lean/TetraStereo/DigitsSemi.lean#L34) · [`pull`](lean/TetraStereo/DigitsSemi.lean#L40) · [`lower`](lean/TetraStereo/DigitsSemi.lean#L53) · [`minus`](lean/TetraStereo/DigitsSemi.lean#L63) · [`scale`](lean/TetraStereo/DigitsSemi.lean#L67)

## DigitsTheorem

[`shifted`](lean/TetraStereo/DigitsTheorem.lean#L13) · [`interpolate`](lean/TetraStereo/DigitsTheorem.lean#L25) · [`horizon`](lean/TetraStereo/DigitsTheorem.lean#L40)

## DiscountBound

[`cut_apply`](lean/TetraStereo/DiscountBound.lean#L19) · [`cut_slack`](lean/TetraStereo/DiscountBound.lean#L29) · [`bound`](lean/TetraStereo/DiscountBound.lean#L40)

## DiscountDegree

[`map_linF`](lean/TetraStereo/DiscountDegree.lean#L17) · [`swap_linF`](lean/TetraStereo/DiscountDegree.lean#L24) · [`pencil_degree`](lean/TetraStereo/DiscountDegree.lean#L31) · [`span_count`](lean/TetraStereo/DiscountDegree.lean#L49)

## DiscountGerm

[`Near.add`](lean/TetraStereo/DiscountGerm.lean#L18) · [`Near.mul`](lean/TetraStereo/DiscountGerm.lean#L22) · [`Near.div`](lean/TetraStereo/DiscountGerm.lean#L26) · [`Near.unique`](lean/TetraStereo/DiscountGerm.lean#L30) · [`near_const`](lean/TetraStereo/DiscountGerm.lean#L33) · [`near_rat`](lean/TetraStereo/DiscountGerm.lean#L35) · [`near_zero`](lean/TetraStereo/DiscountGerm.lean#L39) · [`near_one`](lean/TetraStereo/DiscountGerm.lean#L40) · [`Near.pow`](lean/TetraStereo/DiscountGerm.lean#L42) · [`Near.eval`](lean/TetraStereo/DiscountGerm.lean#L47) · [`factor`](lean/TetraStereo/DiscountGerm.lean#L53)

## DiscountOrders

[`leading`](lean/TetraStereo/DiscountOrders.lean#L13) · [`near_sum`](lean/TetraStereo/DiscountOrders.lean#L24) · [`shifted`](lean/TetraStereo/DiscountOrders.lean#L32) · [`low_degree`](lean/TetraStereo/DiscountOrders.lean#L44) · [`specialize`](lean/TetraStereo/DiscountOrders.lean#L63)

## DiscountRank

[`span_rank`](lean/TetraStereo/DiscountRank.lean#L15)

## DiscountSaddle

[`slack`](lean/TetraStereo/DiscountSaddle.lean#L13) · [`emb_sum`](lean/TetraStereo/DiscountSaddle.lean#L37) · [`emb_rat`](lean/TetraStereo/DiscountSaddle.lean#L44) · [`lift_slack`](lean/TetraStereo/DiscountSaddle.lean#L47) · [`emb_value`](lean/TetraStereo/DiscountSaddle.lean#L60) · [`emb_den`](lean/TetraStereo/DiscountSaddle.lean#L68) · [`den_pos`](lean/TetraStereo/DiscountSaddle.lean#L74)

## DiscountTheorem

[`stochastic_degree`](lean/TetraStereo/DiscountTheorem.lean#L15)

## EndpointClassification

[`Sharp.rational`](lean/TetraStereo/EndpointClassification.lean#L21) · [`endpoint_error`](lean/TetraStereo/EndpointClassification.lean#L27) · [`rational_construction`](lean/TetraStereo/EndpointClassification.lean#L55) · [`rational_iff`](lean/TetraStereo/EndpointClassification.lean#L79)

## EndpointExact

[`width_lower`](lean/TetraStereo/EndpointExact.lean#L15) · [`below_width`](lean/TetraStereo/EndpointExact.lean#L19) · [`count_lower`](lean/TetraStereo/EndpointExact.lean#L33) · [`cast_hits`](lean/TetraStereo/EndpointExact.lean#L66) · [`small_row`](lean/TetraStereo/EndpointExact.lean#L70) · [`word_lower`](lean/TetraStereo/EndpointExact.lean#L83) · [`uniform_word`](lean/TetraStereo/EndpointExact.lean#L95) · [`exact_cost`](lean/TetraStereo/EndpointExact.lean#L103)

## EndpointNecessity

[`has_rival`](lean/TetraStereo/EndpointNecessity.lean#L18) · [`score_pencil`](lean/TetraStereo/EndpointNecessity.lean#L31) · [`score_menu`](lean/TetraStereo/EndpointNecessity.lean#L38) · [`budget_iff`](lean/TetraStereo/EndpointNecessity.lean#L45) · [`pole_cut`](lean/TetraStereo/EndpointNecessity.lean#L51) · [`closure_lower`](lean/TetraStereo/EndpointNecessity.lean#L62) · [`rational_sequence`](lean/TetraStereo/EndpointNecessity.lean#L73) · [`rational_limit`](lean/TetraStereo/EndpointNecessity.lean#L88) · [`coefficient`](lean/TetraStereo/EndpointNecessity.lean#L105) · [`strict_gap`](lean/TetraStereo/EndpointNecessity.lean#L116)

## EndpointOscillation

[`cost_bounds`](lean/TetraStereo/EndpointOscillation.lean#L13) · [`cost_limit`](lean/TetraStereo/EndpointOscillation.lean#L24) · [`phase`](lean/TetraStereo/EndpointOscillation.lean#L38) · [`recurrent`](lean/TetraStereo/EndpointOscillation.lean#L47) · [`threshold`](lean/TetraStereo/EndpointOscillation.lean#L75) · [`eventual_exact`](lean/TetraStereo/EndpointOscillation.lean#L91)

## EndpointTable

[`terminal`](lean/TetraStereo/EndpointTable.lean#L16) · [`binary`](lean/TetraStereo/EndpointTable.lean#L18) · [`wins`](lean/TetraStereo/EndpointTable.lean#L22) · [`column`](lean/TetraStereo/EndpointTable.lean#L28) · [`row`](lean/TetraStereo/EndpointTable.lean#L35) · [`cut`](lean/TetraStereo/EndpointTable.lean#L40) · [`antichain`](lean/TetraStereo/EndpointTable.lean#L49) · [`realization`](lean/TetraStereo/EndpointTable.lean#L69)

## FourCheck

[`range`](lean/TetraStereo/FourCheck.lean#L12) · [`classified`](lean/TetraStereo/FourCheck.lean#L17) · [`check_100`](lean/TetraStereo/FourCheck.lean#L53)

## FourCount

[`same`](lean/TetraStereo/FourCount.lean#L17) · [`counted`](lean/TetraStereo/FourCount.lean#L48) · [`census`](lean/TetraStereo/FourCount.lean#L66)

## FourTable

[`ranked`](lean/TetraStereo/FourTable.lean#L21)

## FramingAdjoin

[`adjoin`](lean/TetraStereo/FramingAdjoin.lean#L22)

## FramingCoarse

[`eval`](lean/TetraStereo/FramingCoarse.lean#L17) · [`square`](lean/TetraStereo/FramingCoarse.lean#L21) · [`compressed`](lean/TetraStereo/FramingCoarse.lean#L40) · [`coarse`](lean/TetraStereo/FramingCoarse.lean#L72)

## FramingCongruence

[`congruence`](lean/TetraStereo/FramingCongruence.lean#L12)

## FramingConverse

[`at_zero`](lean/TetraStereo/FramingConverse.lean#L18) · [`upward`](lean/TetraStereo/FramingConverse.lean#L21) · [`representation`](lean/TetraStereo/FramingConverse.lean#L37) · [`reconstruct`](lean/TetraStereo/FramingConverse.lean#L52)

## FramingCouple

[`opposite`](lean/TetraStereo/FramingCouple.lean#L19) · [`positive`](lean/TetraStereo/FramingCouple.lean#L27) · [`nonempty`](lean/TetraStereo/FramingCouple.lean#L33) · [`total`](lean/TetraStereo/FramingCouple.lean#L47) · [`couple`](lean/TetraStereo/FramingCouple.lean#L58)

## FramingEscalate

[`support`](lean/TetraStereo/FramingEscalate.lean#L21) · [`dominates`](lean/TetraStereo/FramingEscalate.lean#L29) · [`escalate`](lean/TetraStereo/FramingEscalate.lean#L43)

## FramingExamples

[`orders`](lean/TetraStereo/FramingExamples.lean#L27) · [`equilibrium`](lean/TetraStereo/FramingExamples.lean#L37) · [`linear`](lean/TetraStereo/FramingExamples.lean#L48) · [`alternating_equilibrium`](lean/TetraStereo/FramingExamples.lean#L53) · [`quadratic`](lean/TetraStereo/FramingExamples.lean#L58)

## FramingFixed

[`rank_scale`](lean/TetraStereo/FramingFixed.lean#L16) · [`ext_col`](lean/TetraStereo/FramingFixed.lean#L26) · [`equilibrium`](lean/TetraStereo/FramingFixed.lean#L46) · [`invariant`](lean/TetraStereo/FramingFixed.lean#L55) · [`test`](lean/TetraStereo/FramingFixed.lean#L66)

## FramingFlow

[`edge_order`](lean/TetraStereo/FramingFlow.lean#L30) · [`route_step`](lean/TetraStereo/FramingFlow.lean#L44) · [`routed.add`](lean/TetraStereo/FramingFlow.lean#L53) · [`routed.mul`](lean/TetraStereo/FramingFlow.lean#L62) · [`zero`](lean/TetraStereo/FramingFlow.lean#L70) · [`path`](lean/TetraStereo/FramingFlow.lean#L74) · [`route`](lean/TetraStereo/FramingFlow.lean#L82)

## FramingGame

[`normal`](lean/TetraStereo/FramingGame.lean#L15) · [`game`](lean/TetraStereo/FramingGame.lean#L20) · [`reweight`](lean/TetraStereo/FramingGame.lean#L50) · [`single`](lean/TetraStereo/FramingGame.lean#L54)

## FramingIncrease

[`increase`](lean/TetraStereo/FramingIncrease.lean#L15)

## FramingInsert

[`insert`](lean/TetraStereo/FramingInsert.lean#L15)

## FramingLabels

[`labels`](lean/TetraStereo/FramingLabels.lean#L15)

## FramingLimit

[`row_limit`](lean/TetraStereo/FramingLimit.lean#L20) · [`gap_limit`](lean/TetraStereo/FramingLimit.lean#L39) · [`int_exists`](lean/TetraStereo/FramingLimit.lean#L58)

## FramingLinear

[`scaled`](lean/TetraStereo/FramingLinear.lean#L15) · [`private_linear`](lean/TetraStereo/FramingLinear.lean#L46) · [`selected`](lean/TetraStereo/FramingLinear.lean#L80)

## FramingOrdinal

[`strong`](lean/TetraStereo/FramingOrdinal.lean#L19) · [`both_sides`](lean/TetraStereo/FramingOrdinal.lean#L42) · [`two`](lean/TetraStereo/FramingOrdinal.lean#L57) · [`two_iff`](lean/TetraStereo/FramingOrdinal.lean#L77)

## FramingPrefix

[`onside`](lean/TetraStereo/FramingPrefix.lean#L17) · [`mass_pos`](lean/TetraStereo/FramingPrefix.lean#L25) · [`cut_mass`](lean/TetraStereo/FramingPrefix.lean#L33) · [`steps`](lean/TetraStereo/FramingPrefix.lean#L41) · [`decompose`](lean/TetraStereo/FramingPrefix.lean#L77)

## FramingPriority

[`assign`](lean/TetraStereo/FramingPriority.lean#L16) · [`compare`](lean/TetraStereo/FramingPriority.lean#L25) · [`priority_all`](lean/TetraStereo/FramingPriority.lean#L34) · [`rank_entry`](lean/TetraStereo/FramingPriority.lean#L50) · [`entry`](lean/TetraStereo/FramingPriority.lean#L55) · [`power`](lean/TetraStereo/FramingPriority.lean#L66)

## FramingPrivate

[`left`](lean/TetraStereo/FramingPrivate.lean#L19) · [`outside_private`](lean/TetraStereo/FramingPrivate.lean#L49) · [`flow_score`](lean/TetraStereo/FramingPrivate.lean#L68) · [`flow_kills`](lean/TetraStereo/FramingPrivate.lean#L73)

## FramingRound

[`approximate`](lean/TetraStereo/FramingRound.lean#L20) · [`approximate_m`](lean/TetraStereo/FramingRound.lean#L34) · [`odd_det`](lean/TetraStereo/FramingRound.lean#L45)

## FramingRows

[`score_row`](lean/TetraStereo/FramingRows.lean#L17) · [`row_kernel`](lean/TetraStereo/FramingRows.lean#L25) · [`int_frame`](lean/TetraStereo/FramingRows.lean#L41)

## FramingUpper

[`penalty`](lean/TetraStereo/FramingUpper.lean#L16) · [`kills`](lean/TetraStereo/FramingUpper.lean#L35) · [`height`](lean/TetraStereo/FramingUpper.lean#L47) · [`upper`](lean/TetraStereo/FramingUpper.lean#L61) · [`external`](lean/TetraStereo/FramingUpper.lean#L73)

## GameAlternative

[`compact_simplex`](lean/TetraStereo/GameAlternative.lean#L21) · [`quad`](lean/TetraStereo/GameAlternative.lean#L30) · [`first_order`](lean/TetraStereo/GameAlternative.lean#L46) · [`alternative`](lean/TetraStereo/GameAlternative.lean#L85)

## GameBalance

[`balance_real`](lean/TetraStereo/GameBalance.lean#L12) · [`balance_rat`](lean/TetraStereo/GameBalance.lean#L63) · [`total_mul`](lean/TetraStereo/GameBalance.lean#L108) · [`inv_lift`](lean/TetraStereo/GameBalance.lean#L114) · [`balance`](lean/TetraStereo/GameBalance.lean#L126)

## GameBinaryValues

[`binary_implement`](lean/TetraStereo/GameBinaryValues.lean#L15) · [`end_value`](lean/TetraStereo/GameBinaryValues.lean#L60) · [`binary_values`](lean/TetraStereo/GameBinaryValues.lean#L67)

## GameCharacterization

[`bracket`](lean/TetraStereo/GameCharacterization.lean#L18) · [`saddle_rate`](lean/TetraStereo/GameCharacterization.lean#L32) · [`has_limit`](lean/TetraStereo/GameCharacterization.lean#L59) · [`rational_game`](lean/TetraStereo/GameCharacterization.lean#L73) · [`characterization`](lean/TetraStereo/GameCharacterization.lean#L83)

## GameClassification

[`LowerBounds`](lean/TetraStereo/GameClassification.lean#L23) · [`algebraic_limit`](lean/TetraStereo/GameClassification.lean#L37) · [`minimal_count`](lean/TetraStereo/GameClassification.lean#L43) · [`single_count`](lean/TetraStereo/GameClassification.lean#L56) · [`both_minima`](lean/TetraStereo/GameClassification.lean#L65)

## GameControl

[`norm_pos`](lean/TetraStereo/GameControl.lean#L25) · [`bound_wait`](lean/TetraStereo/GameControl.lean#L29) · [`joint_flip`](lean/TetraStereo/GameControl.lean#L44) · [`joint_aux`](lean/TetraStereo/GameControl.lean#L51) · [`row_control`](lean/TetraStereo/GameControl.lean#L56) · [`col_control`](lean/TetraStereo/GameControl.lean#L69) · [`equalizers_force`](lean/TetraStereo/GameControl.lean#L86)

## GameCost

[`dual`](lean/TetraStereo/GameCost.lean#L29) · [`scaled_word`](lean/TetraStereo/GameCost.lean#L44) · [`sharp_estimate`](lean/TetraStereo/GameCost.lean#L62) · [`sharp_cost`](lean/TetraStereo/GameCost.lean#L91) · [`endpoint`](lean/TetraStereo/GameCost.lean#L101)

## GameDegree

[`invariant_degree`](lean/TetraStereo/GameDegree.lean#L15) · [`partial_inverse`](lean/TetraStereo/GameDegree.lean#L39) · [`finite_differentiation`](lean/TetraStereo/GameDegree.lean#L53)

## GameDeterministic

[`block_column`](lean/TetraStereo/GameDeterministic.lean#L20) · [`block_row`](lean/TetraStereo/GameDeterministic.lean#L26) · [`doubled_equalizers`](lean/TetraStereo/GameDeterministic.lean#L32) · [`algebraic_deterministic`](lean/TetraStereo/GameDeterministic.lean#L51)

## GameEndpoint

[`rational_saddle`](lean/TetraStereo/GameEndpoint.lean#L19)

## GameExtract

[`extract_pos`](lean/TetraStereo/GameExtract.lean#L27) · [`rev`](lean/TetraStereo/GameExtract.lean#L85) · [`extract`](lean/TetraStereo/GameExtract.lean#L90)

## GameField

[`liftQ_apply`](lean/TetraStereo/GameField.lean#L21) · [`field_model`](lean/TetraStereo/GameField.lean#L24) · [`algebraic_model`](lean/TetraStereo/GameField.lean#L66)

## GameLimit

[`compactMix`](lean/TetraStereo/GameLimit.lean#L17) · [`gap_limit`](lean/TetraStereo/GameLimit.lean#L29) · [`pos_mass`](lean/TetraStereo/GameLimit.lean#L39) · [`restrict_win`](lean/TetraStereo/GameLimit.lean#L57) · [`positive_limit`](lean/TetraStereo/GameLimit.lean#L88)

## GameLower

[`live_bound`](lean/TetraStereo/GameLower.lean#L18) · [`swap`](lean/TetraStereo/GameLower.lean#L55) · [`two_obstruction`](lean/TetraStereo/GameLower.lean#L59) · [`lower`](lean/TetraStereo/GameLower.lean#L84)

## GameNecessity

[`map_linQ`](lean/TetraStereo/GameNecessity.lean#L17) · [`swap_linQ`](lean/TetraStereo/GameNecessity.lean#L24) · [`pencil_degree`](lean/TetraStereo/GameNecessity.lean#L31) · [`span_count`](lean/TetraStereo/GameNecessity.lean#L49) · [`gap_lin`](lean/TetraStereo/GameNecessity.lean#L60) · [`equalizers_degree`](lean/TetraStereo/GameNecessity.lean#L65) · [`deterministic_iff`](lean/TetraStereo/GameNecessity.lean#L101)

## GameOptimal

[`entry`](lean/TetraStereo/GameOptimal.lean#L19) · [`quick`](lean/TetraStereo/GameOptimal.lean#L27) · [`minimal_game`](lean/TetraStereo/GameOptimal.lean#L45)

## GamePlay

[`joint_mono`](lean/TetraStereo/GamePlay.lean#L43) · [`joint_const`](lean/TetraStereo/GamePlay.lean#L48) · [`Control.tail`](lean/TetraStereo/GamePlay.lean#L72) · [`Control.stage_exact`](lean/TetraStereo/GamePlay.lean#L101) · [`Control.limit`](lean/TetraStereo/GamePlay.lean#L120)

## GamePositive

[`good_open`](lean/TetraStereo/GamePositive.lean#L20) · [`positive_pencil`](lean/TetraStereo/GamePositive.lean#L31)

## GameQuadratic

[`quadratic_data`](lean/TetraStereo/GameQuadratic.lean#L16) · [`singleLoop_eq`](lean/TetraStereo/GameQuadratic.lean#L38) · [`side`](lean/TetraStereo/GameQuadratic.lean#L58) · [`quadratic_game`](lean/TetraStereo/GameQuadratic.lean#L73)

## GameSaddle

[`aux_cont`](lean/TetraStereo/GameSaddle.lean#L21) · [`saddle`](lean/TetraStereo/GameSaddle.lean#L26) · [`aux_joint`](lean/TetraStereo/GameSaddle.lean#L68) · [`joint_wait`](lean/TetraStereo/GameSaddle.lean#L77)

## GameUniform

[`saddle_order`](lean/TetraStereo/GameUniform.lean#L18) · [`StrongValue.discounted`](lean/TetraStereo/GameUniform.lean#L54) · [`StrongValue.uniform`](lean/TetraStereo/GameUniform.lean#L78) · [`deterministic_values`](lean/TetraStereo/GameUniform.lean#L90)

## GameValues

[`Control.uniform`](lean/TetraStereo/GameValues.lean#L22) · [`Control.discount`](lean/TetraStereo/GameValues.lean#L40) · [`Control.guarantees`](lean/TetraStereo/GameValues.lean#L88) · [`strong`](lean/TetraStereo/GameValues.lean#L103)

## GameWords

[`int_scale`](lean/TetraStereo/GameWords.lean#L14) · [`integer_blocks`](lean/TetraStereo/GameWords.lean#L29) · [`bit_sum`](lean/TetraStereo/GameWords.lean#L54) · [`coded_gap`](lean/TetraStereo/GameWords.lean#L71) · [`block_coded`](lean/TetraStereo/GameWords.lean#L80)

## HubClosure

[`price_eq`](lean/TetraStereo/HubClosure.lean#L13) · [`Root.realize`](lean/TetraStereo/HubClosure.lean#L28) · [`persistent`](lean/TetraStereo/HubClosure.lean#L42) · [`no_penalty`](lean/TetraStereo/HubClosure.lean#L49)

## HubIrrational

[`Root.main_eq`](lean/TetraStereo/HubIrrational.lean#L10) · [`Root.interval`](lean/TetraStereo/HubIrrational.lean#L16) · [`Root.upper`](lean/TetraStereo/HubIrrational.lean#L25) · [`Root.irrational_limit`](lean/TetraStereo/HubIrrational.lean#L53) · [`root_sqrt`](lean/TetraStereo/HubIrrational.lean#L73) · [`nonsquare`](lean/TetraStereo/HubIrrational.lean#L78)

## HubLimits

[`cheap`](lean/TetraStereo/HubLimits.lean#L10) · [`near`](lean/TetraStereo/HubLimits.lean#L13) · [`Root.real_limit`](lean/TetraStereo/HubLimits.lean#L18) · [`four`](lean/TetraStereo/HubLimits.lean#L39) · [`four_estimate`](lean/TetraStereo/HubLimits.lean#L41) · [`integer_limit`](lean/TetraStereo/HubLimits.lean#L69) · [`ratio`](lean/TetraStereo/HubLimits.lean#L81)

## HubModel

[`collapse`](lean/TetraStereo/HubModel.lean#L22) · [`budget`](lean/TetraStereo/HubModel.lean#L29)

## HubReal

[`size`](lean/TetraStereo/HubReal.lean#L20) · [`gap`](lean/TetraStereo/HubReal.lean#L24) · [`least`](lean/TetraStereo/HubReal.lean#L29) · [`feasible`](lean/TetraStereo/HubReal.lean#L55) · [`threshold`](lean/TetraStereo/HubReal.lean#L67) · [`lower`](lean/TetraStereo/HubReal.lean#L78)

## HubRotation

[`step`](lean/TetraStereo/HubRotation.lean#L11) · [`adjust`](lean/TetraStereo/HubRotation.lean#L29)

## InfiniteActual

[`upper_sharp`](lean/TetraStereo/InfiniteActual.lean#L17) · [`lower_sharp`](lean/TetraStereo/InfiniteActual.lean#L30) · [`explicit`](lean/TetraStereo/InfiniteActual.lean#L51) · [`classification`](lean/TetraStereo/InfiniteActual.lean#L63)

## InfiniteBalance

[`cross`](lean/TetraStereo/InfiniteBalance.lean#L20) · [`same`](lean/TetraStereo/InfiniteBalance.lean#L39) · [`criterion`](lean/TetraStereo/InfiniteBalance.lean#L72)

## InfiniteBridge

[`optimum`](lean/TetraStereo/InfiniteBridge.lean#L23) · [`cheapest`](lean/TetraStereo/InfiniteBridge.lean#L29) · [`fee_norm`](lean/TetraStereo/InfiniteBridge.lean#L32)

## InfiniteCheap

[`disjoint`](lean/TetraStereo/InfiniteCheap.lean#L27) · [`layers`](lean/TetraStereo/InfiniteCheap.lean#L35) · [`balance`](lean/TetraStereo/InfiniteCheap.lean#L70) · [`prepend`](lean/TetraStereo/InfiniteCheap.lean#L75)

## InfiniteClassification

[`inhabited`](lean/TetraStereo/InfiniteClassification.lean#L18) · [`realize`](lean/TetraStereo/InfiniteClassification.lean#L37) · [`integer`](lean/TetraStereo/InfiniteClassification.lean#L44) · [`explicit`](lean/TetraStereo/InfiniteClassification.lean#L54) · [`classification`](lean/TetraStereo/InfiniteClassification.lean#L80)

## InfiniteCluster

[`stable`](lean/TetraStereo/InfiniteCluster.lean#L19) · [`cluster`](lean/TetraStereo/InfiniteCluster.lean#L34) · [`cost_limit`](lean/TetraStereo/InfiniteCluster.lean#L63)

## InfiniteCompact

[`one`](lean/TetraStereo/InfiniteCompact.lean#L20) · [`step_bound`](lean/TetraStereo/InfiniteCompact.lean#L43) · [`bounded`](lean/TetraStereo/InfiniteCompact.lean#L56) · [`box`](lean/TetraStereo/InfiniteCompact.lean#L69)

## InfiniteEndpoints

[`exists_tower`](lean/TetraStereo/InfiniteEndpoints.lean#L17) · [`lower_sharp`](lean/TetraStereo/InfiniteEndpoints.lean#L32) · [`Deck.nonempty`](lean/TetraStereo/InfiniteEndpoints.lean#L51) · [`upper_sharp`](lean/TetraStereo/InfiniteEndpoints.lean#L61) · [`all_coefficients`](lean/TetraStereo/InfiniteEndpoints.lean#L70) · [`balance_move`](lean/TetraStereo/InfiniteEndpoints.lean#L79)

## InfiniteExtremes

[`denom_pos`](lean/TetraStereo/InfiniteExtremes.lean#L19) · [`cheap_sequence`](lean/TetraStereo/InfiniteExtremes.lean#L23) · [`endpoints`](lean/TetraStereo/InfiniteExtremes.lean#L60) · [`cheap_endpoint`](lean/TetraStereo/InfiniteExtremes.lean#L87) · [`dear_endpoint`](lean/TetraStereo/InfiniteExtremes.lean#L103)

## InfiniteGrade

[`grade`](lean/TetraStereo/InfiniteGrade.lean#L32)

## InfiniteInterior

[`buffer_pos`](lean/TetraStereo/InfiniteInterior.lean#L23) · [`gain_plus`](lean/TetraStereo/InfiniteInterior.lean#L26) · [`slack`](lean/TetraStereo/InfiniteInterior.lean#L34) · [`strict`](lean/TetraStereo/InfiniteInterior.lean#L67) · [`perturb_lim`](lean/TetraStereo/InfiniteInterior.lean#L76)

## InfiniteJoin

[`kept`](lean/TetraStereo/InfiniteJoin.lean#L14) · [`front_eq`](lean/TetraStereo/InfiniteJoin.lean#L17) · [`Tile.profile`](lean/TetraStereo/InfiniteJoin.lean#L75)

## InfiniteLayers

[`unique_profile`](lean/TetraStereo/InfiniteLayers.lean#L16) · [`ceiling`](lean/TetraStereo/InfiniteLayers.lean#L28) · [`singletons`](lean/TetraStereo/InfiniteLayers.lean#L40) · [`all_real`](lean/TetraStereo/InfiniteLayers.lean#L49)

## InfiniteLower

[`accumulation`](lean/TetraStereo/InfiniteLower.lean#L24) · [`compact`](lean/TetraStereo/InfiniteLower.lean#L33) · [`attain`](lean/TetraStereo/InfiniteLower.lean#L54)

## InfiniteMass

[`gain_eq`](lean/TetraStereo/InfiniteMass.lean#L21) · [`row_mass`](lean/TetraStereo/InfiniteMass.lean#L31) · [`transfers`](lean/TetraStereo/InfiniteMass.lean#L42) · [`penultimate`](lean/TetraStereo/InfiniteMass.lean#L63) · [`level_bound`](lean/TetraStereo/InfiniteMass.lean#L96)

## InfiniteMixed

[`leading`](lean/TetraStereo/InfiniteMixed.lean#L23) · [`safe_eventual`](lean/TetraStereo/InfiniteMixed.lean#L44)

## InfinitePeriod

[`ceil_shift`](lean/TetraStereo/InfinitePeriod.lean#L27) · [`identity`](lean/TetraStereo/InfinitePeriod.lean#L32) · [`works`](lean/TetraStereo/InfinitePeriod.lean#L46) · [`minimal`](lean/TetraStereo/InfinitePeriod.lean#L54) · [`least`](lean/TetraStereo/InfinitePeriod.lean#L93)

## InfinitePoles

[`realized`](lean/TetraStereo/InfinitePoles.lean#L18) · [`native`](lean/TetraStereo/InfinitePoles.lean#L42) · [`auxiliary`](lean/TetraStereo/InfinitePoles.lean#L67)

## InfiniteProfile

[`relay`](lean/TetraStereo/InfiniteProfile.lean#L14) · [`closure`](lean/TetraStereo/InfiniteProfile.lean#L63) · [`empty_layers`](lean/TetraStereo/InfiniteProfile.lean#L79) · [`empty_price`](lean/TetraStereo/InfiniteProfile.lean#L84)

## InfiniteRatios

[`add`](lean/TetraStereo/InfiniteRatios.lean#L24) · [`scale`](lean/TetraStereo/InfiniteRatios.lean#L28) · [`shift`](lean/TetraStereo/InfiniteRatios.lean#L32) · [`fixed`](lean/TetraStereo/InfiniteRatios.lean#L38) · [`times`](lean/TetraStereo/InfiniteRatios.lean#L44) · [`lin`](lean/TetraStereo/InfiniteRatios.lean#L51) · [`ceil`](lean/TetraStereo/InfiniteRatios.lean#L56) · [`upper`](lean/TetraStereo/InfiniteRatios.lean#L75) · [`coeff`](lean/TetraStereo/InfiniteRatios.lean#L89)

## InfiniteRecovery

[`recovery`](lean/TetraStereo/InfiniteRecovery.lean#L17) · [`charge_recover`](lean/TetraStereo/InfiniteRecovery.lean#L55) · [`lower`](lean/TetraStereo/InfiniteRecovery.lean#L65)

## InfiniteRescale

[`scale_entry`](lean/TetraStereo/InfiniteRescale.lean#L39) · [`recover`](lean/TetraStereo/InfiniteRescale.lean#L43) · [`normalized`](lean/TetraStereo/InfiniteRescale.lean#L62) · [`fee`](lean/TetraStereo/InfiniteRescale.lean#L73) · [`continuous_gain`](lean/TetraStereo/InfiniteRescale.lean#L78) · [`continuous_margin`](lean/TetraStereo/InfiniteRescale.lean#L83) · [`continuous_charge`](lean/TetraStereo/InfiniteRescale.lean#L88)

## InfiniteRound

[`rounded`](lean/TetraStereo/InfiniteRound.lean#L22) · [`terminal`](lean/TetraStereo/InfiniteRound.lean#L35) · [`count_limit`](lean/TetraStereo/InfiniteRound.lean#L44) · [`recover_words`](lean/TetraStereo/InfiniteRound.lean#L61)

## InfiniteSlots

[`slots`](lean/TetraStereo/InfiniteSlots.lean#L19)

## InfiniteSpectrum

[`Triple.price`](lean/TetraStereo/InfiniteSpectrum.lean#L16) · [`recurrence`](lean/TetraStereo/InfiniteSpectrum.lean#L67) · [`spectrum`](lean/TetraStereo/InfiniteSpectrum.lean#L74)

## InfiniteSpectrumAll

[`spectrum`](lean/TetraStereo/InfiniteSpectrumAll.lean#L19)

## InfiniteThree

[Definitions and proof fields](lean/TetraStereo/InfiniteThree.lean)

## InfiniteTriple

[`step`](lean/TetraStereo/InfiniteTriple.lean#L17) · [`layers`](lean/TetraStereo/InfiniteTriple.lean#L22) · [`split`](lean/TetraStereo/InfiniteTriple.lean#L63)

## InfiniteTwo

[`extend`](lean/TetraStereo/InfiniteTwo.lean#L19) · [`multi`](lean/TetraStereo/InfiniteTwo.lean#L36) · [`one_layers`](lean/TetraStereo/InfiniteTwo.lean#L86) · [`one_price`](lean/TetraStereo/InfiniteTwo.lean#L89) · [`two`](lean/TetraStereo/InfiniteTwo.lean#L92)

## InfiniteUpper

[`split`](lean/TetraStereo/InfiniteUpper.lean#L17) · [`cost`](lean/TetraStereo/InfiniteUpper.lean#L54) · [`single_cost`](lean/TetraStereo/InfiniteUpper.lean#L78) · [`upper_sharp`](lean/TetraStereo/InfiniteUpper.lean#L88)

## InfiniteWitness

[`price`](lean/TetraStereo/InfiniteWitness.lean#L21) · [`upper`](lean/TetraStereo/InfiniteWitness.lean#L50) · [`lower`](lean/TetraStereo/InfiniteWitness.lean#L63)

## IsolationBalance

[`strict_sign`](lean/TetraStereo/IsolationBalance.lean#L22) · [`axis`](lean/TetraStereo/IsolationBalance.lean#L31) · [`balance_failure`](lean/TetraStereo/IsolationBalance.lean#L81)

## IsolationDual

[`mass_bound`](lean/TetraStereo/IsolationDual.lean#L13) · [`two_sided`](lean/TetraStereo/IsolationDual.lean#L82)

## IsolationPacking

[`order_digit`](lean/TetraStereo/IsolationPacking.lean#L18) · [`slot_unique`](lean/TetraStereo/IsolationPacking.lean#L49) · [`extra_digit`](lean/TetraStereo/IsolationPacking.lean#L61) · [`strict_power_gap`](lean/TetraStereo/IsolationPacking.lean#L109)

## IsolationResidual

[`missing_row`](lean/TetraStereo/IsolationResidual.lean#L15) · [`compressed`](lean/TetraStereo/IsolationResidual.lean#L67) · [`delete_sep`](lean/TetraStereo/IsolationResidual.lean#L85)

## IsolationSeparation

[`open_orthant`](lean/TetraStereo/IsolationSeparation.lean#L16) · [`orthant_sep`](lean/TetraStereo/IsolationSeparation.lean#L21) · [`coefficients`](lean/TetraStereo/IsolationSeparation.lean#L50) · [`normalized_separator`](lean/TetraStereo/IsolationSeparation.lean#L61)

## JointCases

[`coverage`](lean/TetraStereo/JointCases.lean#L46) · [`all_cases`](lean/TetraStereo/JointCases.lean#L51)

## LawCore

[`lin_ext`](lean/TetraStereo/LawCore.lean#L33) · [`pair_ext`](lean/TetraStereo/LawCore.lean#L38) · [`tr_ext`](lean/TetraStereo/LawCore.lean#L43) · [`full`](lean/TetraStereo/LawCore.lean#L46) · [`unique_aggregate`](lean/TetraStereo/LawCore.lean#L65) · [`no_coordinate`](lean/TetraStereo/LawCore.lean#L91)

## LawExact

[`tests_unique`](lean/TetraStereo/LawExact.lean#L30) · [`coeff_unique`](lean/TetraStereo/LawExact.lean#L39) · [`field_coord`](lean/TetraStereo/LawExact.lean#L46) · [`prescribed_laws`](lean/TetraStereo/LawExact.lean#L62)

## LawExistence

[`pull_undo`](lean/TetraStereo/LawExistence.lean#L19) · [`transform_onto`](lean/TetraStereo/LawExistence.lean#L29) · [`existence`](lean/TetraStereo/LawExistence.lean#L36) · [`parameter_unique`](lean/TetraStereo/LawExistence.lean#L54)

## LawField

[`coarse_trans`](lean/TetraStereo/LawField.lean#L16) · [`lin_coarse`](lean/TetraStereo/LawField.lean#L22) · [`field_span`](lean/TetraStereo/LawField.lean#L31)

## LawGap

[`pair_pos`](lean/TetraStereo/LawGap.lean#L11) · [`duplicate`](lean/TetraStereo/LawGap.lean#L20) · [`small_gap`](lean/TetraStereo/LawGap.lean#L46) · [`reduced_block`](lean/TetraStereo/LawGap.lean#L62) · [`automatic`](lean/TetraStereo/LawGap.lean#L76)

## LawHistory

[`law_secure`](lean/TetraStereo/LawHistory.lean#L16) · [`law_unique`](lean/TetraStereo/LawHistory.lean#L30)

## LawPhysical

[`physical_eq`](lean/TetraStereo/LawPhysical.lean#L29) · [`transform_tr`](lean/TetraStereo/LawPhysical.lean#L49) · [`physical_tr`](lean/TetraStereo/LawPhysical.lean#L54) · [`pack_sum`](lean/TetraStereo/LawPhysical.lean#L58) · [`pack_equiv`](lean/TetraStereo/LawPhysical.lean#L62) · [`pull_inj`](lean/TetraStereo/LawPhysical.lean#L86) · [`pack_pair`](lean/TetraStereo/LawPhysical.lean#L98) · [`transformed`](lean/TetraStereo/LawPhysical.lean#L110) · [`physical_whole`](lean/TetraStereo/LawPhysical.lean#L123)

## LawRecognition

[`pack_scale`](lean/TetraStereo/LawRecognition.lean#L15) · [`single_pack`](lean/TetraStereo/LawRecognition.lean#L18) · [`physical_support`](lean/TetraStereo/LawRecognition.lean#L29) · [`aggregate_pos`](lean/TetraStereo/LawRecognition.lean#L39) · [`recognition`](lean/TetraStereo/LawRecognition.lean#L43) · [`mixed_difference`](lean/TetraStereo/LawRecognition.lean#L64)

## LawSchur

[`exact_form`](lean/TetraStereo/LawSchur.lean#L25) · [`assemble_tr`](lean/TetraStereo/LawSchur.lean#L31) · [`split_iff`](lean/TetraStereo/LawSchur.lean#L38) · [`corner`](lean/TetraStereo/LawSchur.lean#L65) · [`simple`](lean/TetraStereo/LawSchur.lean#L91)

## LawUnique

[`single_normalize`](lean/TetraStereo/LawUnique.lean#L10) · [`prescribed_unique`](lean/TetraStereo/LawUnique.lean#L23)

## LimitArithmetic

[`uniform_bound`](lean/TetraStereo/LimitArithmetic.lean#L18) · [`arithmetic`](lean/TetraStereo/LimitArithmetic.lean#L33)

## LimitCoordinates

[`coordinates`](lean/TetraStereo/LimitCoordinates.lean#L20) · [`compR`](lean/TetraStereo/LimitCoordinates.lean#L62) · [`contR`](lean/TetraStereo/LimitCoordinates.lean#L70) · [`resonant`](lean/TetraStereo/LimitCoordinates.lean#L74)

## LimitDeterminant

[`column_bound`](lean/TetraStereo/LimitDeterminant.lean#L18) · [`det_eigen`](lean/TetraStereo/LimitDeterminant.lean#L34) · [`clear`](lean/TetraStereo/LimitDeterminant.lean#L50) · [`integral_det`](lean/TetraStereo/LimitDeterminant.lean#L61)

## LimitImages

[`lower_field`](lean/TetraStereo/LimitImages.lean#L18) · [`integer_images`](lean/TetraStereo/LimitImages.lean#L57)

## LimitKronecker

[`kronecker`](lean/TetraStereo/LimitKronecker.lean#L17) · [`quantitative`](lean/TetraStereo/LimitKronecker.lean#L54)

## LimitLattice

[`coord`](lean/TetraStereo/LimitLattice.lean#L30) · [`smallint`](lean/TetraStereo/LimitLattice.lean#L33) · [`discrete_box`](lean/TetraStereo/LimitLattice.lean#L40) · [`product_box`](lean/TetraStereo/LimitLattice.lean#L56) · [`radius_pos`](lean/TetraStereo/LimitLattice.lean#L64) · [`box_certificate`](lean/TetraStereo/LimitLattice.lean#L73)

## LimitLifting

[`size_one`](lean/TetraStereo/LimitLifting.lean#L19) · [`growth`](lean/TetraStereo/LimitLifting.lean#L22) · [`approx`](lean/TetraStereo/LimitLifting.lean#L35) · [`combine_real`](lean/TetraStereo/LimitLifting.lean#L75) · [`assemble`](lean/TetraStereo/LimitLifting.lean#L80)

## LimitProjection

[`shortest`](lean/TetraStereo/LimitProjection.lean#L18) · [`back`](lean/TetraStereo/LimitProjection.lean#L52) · [`sep_proj`](lean/TetraStereo/LimitProjection.lean#L73)

## LimitRelations

[`finite_constraints`](lean/TetraStereo/LimitRelations.lean#L29) · [`finite_description`](lean/TetraStereo/LimitRelations.lean#L47)

## LimitTransference

[`perp`](lean/TetraStereo/LimitTransference.lean#L28) · [`reduce_cert`](lean/TetraStereo/LimitTransference.lean#L34) · [`transfer`](lean/TetraStereo/LimitTransference.lean#L71)

## LimitUniform

[`closure_coordinates`](lean/TetraStereo/LimitUniform.lean#L18) · [`uniform`](lean/TetraStereo/LimitUniform.lean#L34)

## LinearInteger

[`RealCertificate.integral`](lean/TetraStereo/LinearInteger.lean#L12) · [`RealCertificate.linear`](lean/TetraStereo/LinearInteger.lean#L54)

## LinearLimit

[`margin`](lean/TetraStereo/LinearLimit.lean#L14) · [`evaluate`](lean/TetraStereo/LinearLimit.lean#L20) · [`feasible`](lean/TetraStereo/LinearLimit.lean#L25) · [`drift`](lean/TetraStereo/LinearLimit.lean#L32) · [`active`](lean/TetraStereo/LinearLimit.lean#L42) · [`certificate`](lean/TetraStereo/LinearLimit.lean#L92) · [`linear_criterion`](lean/TetraStereo/LinearLimit.lean#L121)

## LinearRecur

[`recurrent`](lean/TetraStereo/LinearRecur.lean#L12) · [`escape`](lean/TetraStereo/LinearRecur.lean#L58) · [`vanish`](lean/TetraStereo/LinearRecur.lean#L65) · [`real_test`](lean/TetraStereo/LinearRecur.lean#L71)

## LinearSequence

[`LinearPrice.often`](lean/TetraStereo/LinearSequence.lean#L16) · [`subsequence`](lean/TetraStereo/LinearSequence.lean#L28)

## LinearSimplex

[`ordinal_gap`](lean/TetraStereo/LinearSimplex.lean#L15) · [`only_normal`](lean/TetraStereo/LinearSimplex.lean#L26)

## LinearStable

[`act_lim`](lean/TetraStereo/LinearStable.lean#L13) · [`preserve_sign`](lean/TetraStereo/LinearStable.lean#L19) · [`stable`](lean/TetraStereo/LinearStable.lean#L29)

## MaskBridge

[`stationary_iff`](lean/TetraStereo/MaskBridge.lean#L22) · [`point_le`](lean/TetraStereo/MaskBridge.lean#L39) · [`height_le`](lean/TetraStereo/MaskBridge.lean#L42) · [`identical`](lean/TetraStereo/MaskBridge.lean#L53) · [`nonnegative`](lean/TetraStereo/MaskBridge.lean#L57) · [`price_le`](lean/TetraStereo/MaskBridge.lean#L62)

## MaskCertificate

[`table_gap`](lean/TetraStereo/MaskCertificate.lean#L19) · [`wait_bound`](lean/TetraStereo/MaskCertificate.lean#L25) · [`table_stationary`](lean/TetraStereo/MaskCertificate.lean#L31) · [`normal_wait`](lean/TetraStereo/MaskCertificate.lean#L59)

## MaskDichotomy

[`cubic`](lean/TetraStereo/MaskDichotomy.lean#L13) · [`higher`](lean/TetraStereo/MaskDichotomy.lean#L35)

## MaskExpanded

[`padded_upper`](lean/TetraStereo/MaskExpanded.lean#L14)

## MaskExtra

[`Stationary.rapid`](lean/TetraStereo/MaskExtra.lean#L16) · [`positive`](lean/TetraStereo/MaskExtra.lean#L27) · [`stationary_pos`](lean/TetraStereo/MaskExtra.lean#L33) · [`behavioral_pos`](lean/TetraStereo/MaskExtra.lean#L40) · [`extra_offer`](lean/TetraStereo/MaskExtra.lean#L50) · [`zero_of_upper`](lean/TetraStereo/MaskExtra.lean#L66) · [`extra`](lean/TetraStereo/MaskExtra.lean#L74)

## MaskPadding

[`Avoid.mul_linear`](lean/TetraStereo/MaskPadding.lean#L14) · [`pad_shift`](lean/TetraStereo/MaskPadding.lean#L30) · [`padded_trace`](lean/TetraStereo/MaskPadding.lean#L52)

## MaskScarcity

[`only_one`](lean/TetraStereo/MaskScarcity.lean#L13) · [`scarce_lower`](lean/TetraStereo/MaskScarcity.lean#L31) · [`pattern_count`](lean/TetraStereo/MaskScarcity.lean#L54)

## MaskSwitch

[`capped_nonnegative`](lean/TetraStereo/MaskSwitch.lean#L19) · [`scarce_upper`](lean/TetraStereo/MaskSwitch.lean#L23) · [`scarce`](lean/TetraStereo/MaskSwitch.lean#L49) · [`additional`](lean/TetraStereo/MaskSwitch.lean#L66)

## MaskUpper

[`cubic_upper`](lean/TetraStereo/MaskUpper.lean#L13) · [`bounded_upper`](lean/TetraStereo/MaskUpper.lean#L32)

## PaddingCopies

[`multiplicity_pos`](lean/TetraStereo/PaddingCopies.lean#L22) · [`share_sum`](lean/TetraStereo/PaddingCopies.lean#L30) · [`copy_equalizers`](lean/TetraStereo/PaddingCopies.lean#L41) · [`projection`](lean/TetraStereo/PaddingCopies.lean#L62) · [`pad_absorbing`](lean/TetraStereo/PaddingCopies.lean#L74)

## PaddingPlacement

[`coordinate_injective`](lean/TetraStereo/PaddingPlacement.lean#L16) · [`continuation_placement`](lean/TetraStereo/PaddingPlacement.lean#L28) · [`relabel_continuations`](lean/TetraStereo/PaddingPlacement.lean#L50) · [`minimum_mask_unique`](lean/TetraStereo/PaddingPlacement.lean#L67)

## PaddingRectangle

[`minimumActions_pos`](lean/TetraStereo/PaddingRectangle.lean#L18) · [`Limit.minimumActions_le`](lean/TetraStereo/PaddingRectangle.lean#L22) · [`spare_actions`](lean/TetraStereo/PaddingRectangle.lean#L34) · [`rectangular_optimum`](lean/TetraStereo/PaddingRectangle.lean#L49) · [`prescribed_minimum_mask`](lean/TetraStereo/PaddingRectangle.lean#L84) · [`minimum_mask_iff`](lean/TetraStereo/PaddingRectangle.lean#L117)

## PencilAffine

[`up_one`](lean/TetraStereo/PencilAffine.lean#L15) · [`up_mul`](lean/TetraStereo/PencilAffine.lean#L17) · [`dot_one`](lean/TetraStereo/PencilAffine.lean#L23) · [`constrained`](lean/TetraStereo/PencilAffine.lean#L32) · [`isUnit_of_lift`](lean/TetraStereo/PencilAffine.lean#L56) · [`lift_inv`](lean/TetraStereo/PencilAffine.lean#L64)

## PencilField

[`span_eq`](lean/TetraStereo/PencilField.lean#L16) · [`basis_of_sum`](lean/TetraStereo/PencilField.lean#L52) · [`sum_ne`](lean/TetraStereo/PencilField.lean#L59) · [`unique_of_sum`](lean/TetraStereo/PencilField.lean#L73) · [`lift_transpose`](lean/TetraStereo/PencilField.lean#L81)

## PencilFinal

[`law_of_equalizer`](lean/TetraStereo/PencilFinal.lean#L14) · [`coarse`](lean/TetraStereo/PencilFinal.lean#L30)

## PencilFrame

[`frame_zero`](lean/TetraStereo/PencilFrame.lean#L20) · [`continuous_frame`](lean/TetraStereo/PencilFrame.lean#L24) · [`frame_properties`](lean/TetraStereo/PencilFrame.lean#L30)

## PencilNear

[`near`](lean/TetraStereo/PencilNear.lean#L21)

## PencilNeighborhood

[`admit_frames`](lean/TetraStereo/PencilNeighborhood.lean#L17) · [`two_frames`](lean/TetraStereo/PencilNeighborhood.lean#L51)

## PencilNormalize

[`prescribe`](lean/TetraStereo/PencilNormalize.lean#L15)

## PencilSpec

[Definitions and proof fields](lean/TetraStereo/PencilSpec.lean)

## PrecisionAll

[`tiny`](lean/TetraStereo/PrecisionAll.lean#L14) · [`approximatePoint`](lean/TetraStereo/PrecisionAll.lean#L25)

## PrecisionBits

[`encode`](lean/TetraStereo/PrecisionBits.lean#L15) · [`bit_price`](lean/TetraStereo/PrecisionBits.lean#L29)

## PrecisionBound

[`limited`](lean/TetraStereo/PrecisionBound.lean#L12) · [`sized`](lean/TetraStereo/PrecisionBound.lean#L31) · [`ready`](lean/TetraStereo/PrecisionBound.lean#L43) · [`limited_obs`](lean/TetraStereo/PrecisionBound.lean#L48)

## PrecisionCurve

[`exact_split`](lean/TetraStereo/PrecisionCurve.lean#L12) · [`curve`](lean/TetraStereo/PrecisionCurve.lean#L46)

## PrecisionDecode

[`maskInv`](lean/TetraStereo/PrecisionDecode.lean#L16) · [`decode_bound`](lean/TetraStereo/PrecisionDecode.lean#L19) · [`restore_grid`](lean/TetraStereo/PrecisionDecode.lean#L50)

## PrecisionExpose

[`lifted`](lean/TetraStereo/PrecisionExpose.lean#L14) · [`prices`](lean/TetraStereo/PrecisionExpose.lean#L28) · [`bonus_den`](lean/TetraStereo/PrecisionExpose.lean#L51) · [`price_den`](lean/TetraStereo/PrecisionExpose.lean#L59)

## PrecisionNormalize

[`normalization`](lean/TetraStereo/PrecisionNormalize.lean#L12) · [`sufficient`](lean/TetraStereo/PrecisionNormalize.lean#L46) · [`fixed_grid`](lean/TetraStereo/PrecisionNormalize.lean#L53) · [`size_matrix`](lean/TetraStereo/PrecisionNormalize.lean#L61)

## PrecisionPath

[`mul`](lean/TetraStereo/PrecisionPath.lean#L19) · [`fixed`](lean/TetraStereo/PrecisionPath.lean#L25) · [`powers`](lean/TetraStereo/PrecisionPath.lean#L28) · [`determinant`](lean/TetraStereo/PrecisionPath.lean#L32) · [`inverse`](lean/TetraStereo/PrecisionPath.lean#L39) · [`observe`](lean/TetraStereo/PrecisionPath.lean#L48) · [`framed`](lean/TetraStereo/PrecisionPath.lean#L50) · [`restored`](lean/TetraStereo/PrecisionPath.lean#L60) · [`defect_reg`](lean/TetraStereo/PrecisionPath.lean#L70) · [`target`](lean/TetraStereo/PrecisionPath.lean#L76)

## PrecisionPolynomial

[`poly_upper`](lean/TetraStereo/PrecisionPolynomial.lean#L14) · [`poly_lower`](lean/TetraStereo/PrecisionPolynomial.lean#L38)

## PrecisionPrescription

[`Window.enlarge`](lean/TetraStereo/PrecisionPrescription.lean#L23) · [`path_bound`](lean/TetraStereo/PrecisionPrescription.lean#L29)

## PrecisionRound

[`round_den`](lean/TetraStereo/PrecisionRound.lean#L14) · [`round_track`](lean/TetraStereo/PrecisionRound.lean#L17) · [`product`](lean/TetraStereo/PrecisionRound.lean#L34) · [`quantize`](lean/TetraStereo/PrecisionRound.lean#L55)

## PrecisionTransfer

[`transport`](lean/TetraStereo/PrecisionTransfer.lean#L14)

## PrecisionWindow

[`data_scale`](lean/TetraStereo/PrecisionWindow.lean#L13)

## RankCharacter

[`chi_zero`](lean/TetraStereo/RankCharacter.lean#L24) · [`chi_add`](lean/TetraStereo/RankCharacter.lean#L26) · [`chi_inj`](lean/TetraStereo/RankCharacter.lean#L32) · [`chi_mul`](lean/TetraStereo/RankCharacter.lean#L36) · [`chi_prim`](lean/TetraStereo/RankCharacter.lean#L42) · [`constant_coeff`](lean/TetraStereo/RankCharacter.lean#L53) · [`mode_ne_zero`](lean/TetraStereo/RankCharacter.lean#L74)

## RankFinal

[`choose`](lean/TetraStereo/RankFinal.lean#L16)

## RankFourier

[`orthogonal`](lean/TetraStereo/RankFourier.lean#L18) · [`inverse`](lean/TetraStereo/RankFourier.lean#L31) · [`constant_of_vanishing`](lean/TetraStereo/RankFourier.lean#L38) · [`translate`](lean/TetraStereo/RankFourier.lean#L49) · [`modes`](lean/TetraStereo/RankFourier.lean#L61)

## RankShift

[`normalize`](lean/TetraStereo/RankShift.lean#L25) · [`unique`](lean/TetraStereo/RankShift.lean#L44) · [`diagonal`](lean/TetraStereo/RankShift.lean#L66)

## RectangularLower

[`extremal_minor`](lean/TetraStereo/RectangularLower.lean#L14) · [`rectangular_lower`](lean/TetraStereo/RectangularLower.lean#L47) · [`localization_cost`](lean/TetraStereo/RectangularLower.lean#L63)

## RectangularMinor

[`square_selection`](lean/TetraStereo/RectangularMinor.lean#L15) · [`row_minor`](lean/TetraStereo/RectangularMinor.lean#L32)

## RectangularOptimal

[`localized_count`](lean/TetraStereo/RectangularOptimal.lean#L14) · [`localized_optimal`](lean/TetraStereo/RectangularOptimal.lean#L36) · [`localization_minima`](lean/TetraStereo/RectangularOptimal.lean#L64)

## RectangularPlay

[`pointwise_rapid`](lean/TetraStereo/RectangularPlay.lean#L23) · [`rapid_start`](lean/TetraStereo/RectangularPlay.lean#L29) · [`rapid_matrices`](lean/TetraStereo/RectangularPlay.lean#L53)

## RowBlocks

[`separate`](lean/TetraStereo/RowBlocks.lean#L27) · [`rate_pos`](lean/TetraStereo/RowBlocks.lean#L33) · [`bound`](lean/TetraStereo/RowBlocks.lean#L37) · [`size`](lean/TetraStereo/RowBlocks.lean#L43) · [`gap_later`](lean/TetraStereo/RowBlocks.lean#L48) · [`gap_earlier`](lean/TetraStereo/RowBlocks.lean#L50) · [`gap_group`](lean/TetraStereo/RowBlocks.lean#L52) · [`active_group`](lean/TetraStereo/RowBlocks.lean#L58) · [`balance`](lean/TetraStereo/RowBlocks.lean#L61) · [`row_balance`](lean/TetraStereo/RowBlocks.lean#L66)

## RowHub

[`separate`](lean/TetraStereo/RowHub.lean#L21) · [`unmarked`](lean/TetraStereo/RowHub.lean#L26) · [`symm`](lean/TetraStereo/RowHub.lean#L36) · [`kernel`](lean/TetraStereo/RowHub.lean#L40) · [`positive`](lean/TetraStereo/RowHub.lean#L54) · [`blocked_all`](lean/TetraStereo/RowHub.lean#L58) · [`charged_all`](lean/TetraStereo/RowHub.lean#L79) · [`single`](lean/TetraStereo/RowHub.lean#L86)

## RowLayers

[`column`](lean/TetraStereo/RowLayers.lean#L16) · [`neutral`](lean/TetraStereo/RowLayers.lean#L29) · [`no_free`](lean/TetraStereo/RowLayers.lean#L57) · [`admissible`](lean/TetraStereo/RowLayers.lean#L66) · [`charged_group`](lean/TetraStereo/RowLayers.lean#L83)

## RowOrdered

[`groups`](lean/TetraStereo/RowOrdered.lean#L15) · [`has_gain`](lean/TetraStereo/RowOrdered.lean#L42) · [`same`](lean/TetraStereo/RowOrdered.lean#L50) · [`unmarked`](lean/TetraStereo/RowOrdered.lean#L60)

## RowSharp

[`sharp_of_run`](lean/TetraStereo/RowSharp.lean#L33) · [`sharp`](lean/TetraStereo/RowSharp.lean#L67) · [`both`](lean/TetraStereo/RowSharp.lean#L74) · [`Hub.exact`](lean/TetraStereo/RowSharp.lean#L80)

## ScaleErase

[`translated_reward`](lean/TetraStereo/ScaleErase.lean#L20) · [`scaled_erase`](lean/TetraStereo/ScaleErase.lean#L25)

## ScaleFrame

[`scale_start`](lean/TetraStereo/ScaleFrame.lean#L10) · [`frame_scaled`](lean/TetraStereo/ScaleFrame.lean#L31) · [`restore_scaled`](lean/TetraStereo/ScaleFrame.lean#L43) · [`restore_cont`](lean/TetraStereo/ScaleFrame.lean#L53) · [`continuous_R`](lean/TetraStereo/ScaleFrame.lean#L63)

## ScaleModel

[`scaled_law`](lean/TetraStereo/ScaleModel.lean#L10)

## ScaleRational

[`sharp_prescription`](lean/TetraStereo/ScaleRational.lean#L10)

## ScaleWitness

[`output_upper`](lean/TetraStereo/ScaleWitness.lean#L13) · [`sharp_pair`](lean/TetraStereo/ScaleWitness.lean#L29)

## SmallApprox

[`Close.masked`](lean/TetraStereo/SmallApprox.lean#L11) · [`approximate`](lean/TetraStereo/SmallApprox.lean#L22)

## SmallBits

[`bump`](lean/TetraStereo/SmallBits.lean#L18) · [`integer`](lean/TetraStereo/SmallBits.lean#L22) · [`zero`](lean/TetraStereo/SmallBits.lean#L25) · [`one`](lean/TetraStereo/SmallBits.lean#L28) · [`two`](lean/TetraStereo/SmallBits.lean#L31) · [`neg`](lean/TetraStereo/SmallBits.lean#L34) · [`mul`](lean/TetraStereo/SmallBits.lean#L38) · [`inv`](lean/TetraStereo/SmallBits.lean#L45) · [`div`](lean/TetraStereo/SmallBits.lean#L51) · [`add`](lean/TetraStereo/SmallBits.lean#L54) · [`sub`](lean/TetraStereo/SmallBits.lean#L69) · [`of_den`](lean/TetraStereo/SmallBits.lean#L72) · [`Grid.bits`](lean/TetraStereo/SmallBits.lean#L85)

## SmallCoeff

[`prod_coeff_bound`](lean/TetraStereo/SmallCoeff.lean#L14) · [`assign_bound`](lean/TetraStereo/SmallCoeff.lean#L31) · [`geo_visible`](lean/TetraStereo/SmallCoeff.lean#L52)

## SmallCubic

[`deg`](lean/TetraStereo/SmallCubic.lean#L14) · [`mon`](lean/TetraStereo/SmallCubic.lean#L15) · [`no_rat`](lean/TetraStereo/SmallCubic.lean#L17) · [`irreducible`](lean/TetraStereo/SmallCubic.lean#L40) · [`target`](lean/TetraStereo/SmallCubic.lean#L48)

## SmallCycle

[`cycle_equal`](lean/TetraStereo/SmallCycle.lean#L23) · [`radical`](lean/TetraStereo/SmallCycle.lean#L45) · [`affine_equal`](lean/TetraStereo/SmallCycle.lean#L74) · [`quadratic`](lean/TetraStereo/SmallCycle.lean#L87)

## SmallDiagonal

[`diagonal_game`](lean/TetraStereo/SmallDiagonal.lean#L12)

## SmallDouble

[`bit_row`](lean/TetraStereo/SmallDouble.lean#L23) · [`bit_col`](lean/TetraStereo/SmallDouble.lean#L29) · [`doubled_equal`](lean/TetraStereo/SmallDouble.lean#L35) · [`twice_degree`](lean/TetraStereo/SmallDouble.lean#L51)

## SmallEncoding

[`source_of_integral`](lean/TetraStereo/SmallEncoding.lean#L17) · [`minimal_bits`](lean/TetraStereo/SmallEncoding.lean#L26) · [`diagonal_bits`](lean/TetraStereo/SmallEncoding.lean#L49)

## SmallFocus

[`Focus.step`](lean/TetraStereo/SmallFocus.lean#L18)

## SmallFrame

[`frame_unit`](lean/TetraStereo/SmallFrame.lean#L11) · [`Scale.small`](lean/TetraStereo/SmallFrame.lean#L31) · [`mv`](lean/TetraStereo/SmallFrame.lean#L41) · [`vm`](lean/TetraStereo/SmallFrame.lean#L46) · [`frames`](lean/TetraStereo/SmallFrame.lean#L53)

## SmallGrid

[`zero`](lean/TetraStereo/SmallGrid.lean#L14) · [`one`](lean/TetraStereo/SmallGrid.lean#L15) · [`neg`](lean/TetraStereo/SmallGrid.lean#L16) · [`add`](lean/TetraStereo/SmallGrid.lean#L19) · [`sub`](lean/TetraStereo/SmallGrid.lean#L23) · [`mul`](lean/TetraStereo/SmallGrid.lean#L26) · [`lift`](lean/TetraStereo/SmallGrid.lean#L30) · [`sum`](lean/TetraStereo/SmallGrid.lean#L33) · [`product`](lean/TetraStereo/SmallGrid.lean#L37) · [`determinant`](lean/TetraStereo/SmallGrid.lean#L44) · [`adj`](lean/TetraStereo/SmallGrid.lean#L52) · [`powers`](lean/TetraStereo/SmallGrid.lean#L66) · [`clear`](lean/TetraStereo/SmallGrid.lean#L78) · [`lower`](lean/TetraStereo/SmallGrid.lean#L83) · [`bump`](lean/TetraStereo/SmallGrid.lean#L99) · [`fit`](lean/TetraStereo/SmallGrid.lean#L103) · [`mul`](lean/TetraStereo/SmallGrid.lean#L106)

## SmallHeight

[`realize`](lean/TetraStereo/SmallHeight.lean#L18)

## SmallInverse

[`rat_det`](lean/TetraStereo/SmallInverse.lean#L11) · [`rat_adjugate`](lean/TetraStereo/SmallInverse.lean#L14) · [`dpow`](lean/TetraStereo/SmallInverse.lean#L19) · [`nonzero`](lean/TetraStereo/SmallInverse.lean#L24) · [`inv`](lean/TetraStereo/SmallInverse.lean#L31) · [`observation`](lean/TetraStereo/SmallInverse.lean#L73) · [`orbit`](lean/TetraStereo/SmallInverse.lean#L81)

## SmallLaw

[`Law.bump`](lean/TetraStereo/SmallLaw.lean#L14) · [`fixed`](lean/TetraStereo/SmallLaw.lean#L17) · [`Law.right`](lean/TetraStereo/SmallLaw.lean#L20) · [`Law.left`](lean/TetraStereo/SmallLaw.lean#L23) · [`Law.positive`](lean/TetraStereo/SmallLaw.lean#L26) · [`Law.reduce`](lean/TetraStereo/SmallLaw.lean#L43) · [`mask_fixed`](lean/TetraStereo/SmallLaw.lean#L56) · [`Large.mono`](lean/TetraStereo/SmallLaw.lean#L64) · [`Large.track`](lean/TetraStereo/SmallLaw.lean#L69) · [`transfer`](lean/TetraStereo/SmallLaw.lean#L72)

## SmallLift

[`law_pos`](lean/TetraStereo/SmallLift.lean#L11) · [`second_gap`](lean/TetraStereo/SmallLift.lean#L20) · [`row_heads`](lean/TetraStereo/SmallLift.lean#L25) · [`split_equal`](lean/TetraStereo/SmallLift.lean#L41)

## SmallMatrix

[`bump`](lean/TetraStereo/SmallMatrix.lean#L18) · [`determinant`](lean/TetraStereo/SmallMatrix.lean#L21) · [`adj`](lean/TetraStereo/SmallMatrix.lean#L43) · [`inverse`](lean/TetraStereo/SmallMatrix.lean#L57) · [`powers`](lean/TetraStereo/SmallMatrix.lean#L68)

## SmallObserve

[`det_boundC`](lean/TetraStereo/SmallObserve.lean#L12) · [`observe`](lean/TetraStereo/SmallObserve.lean#L30)

## SmallOffset

[`Scale.mul`](lean/TetraStereo/SmallOffset.lean#L12) · [`Scale.add`](lean/TetraStereo/SmallOffset.lean#L16) · [`Grid.centered`](lean/TetraStereo/SmallOffset.lean#L22) · [`centered_id`](lean/TetraStereo/SmallOffset.lean#L52)

## SmallPadded

[`from_polynomial`](lean/TetraStereo/SmallPadded.lean#L17) · [`choose_pad`](lean/TetraStereo/SmallPadded.lean#L28) · [`realize_minimum`](lean/TetraStereo/SmallPadded.lean#L44)

## SmallParameter

[`parameters`](lean/TetraStereo/SmallParameter.lean#L13)

## SmallPlacement

[`rank_support`](lean/TetraStereo/SmallPlacement.lean#L28) · [`Sample.count`](lean/TetraStereo/SmallPlacement.lean#L50) · [`Sample.placement`](lean/TetraStereo/SmallPlacement.lean#L60) · [`Sample.align`](lean/TetraStereo/SmallPlacement.lean#L78) · [`Sample.binary_unique`](lean/TetraStereo/SmallPlacement.lean#L105)

## SmallPrimitive

[`source_of_height`](lean/TetraStereo/SmallPrimitive.lean#L13)

## SmallProduct

[`prod_variation`](lean/TetraStereo/SmallProduct.lean#L12) · [`nodes_bound`](lean/TetraStereo/SmallProduct.lean#L30) · [`tiny`](lean/TetraStereo/SmallProduct.lean#L46) · [`reduced`](lean/TetraStereo/SmallProduct.lean#L71) · [`Regular.beta_bounds`](lean/TetraStereo/SmallProduct.lean#L82)

## SmallQuadratic

[`cycle_bits`](lean/TetraStereo/SmallQuadratic.lean#L14) · [`quad_raw`](lean/TetraStereo/SmallQuadratic.lean#L40) · [`quad_bits`](lean/TetraStereo/SmallQuadratic.lean#L68)

## SmallQuant

[`Grid.masked`](lean/TetraStereo/SmallQuant.lean#L11) · [`Rapid.equalizers`](lean/TetraStereo/SmallQuant.lean#L21) · [`real_to_equalizers`](lean/TetraStereo/SmallQuant.lean#L25) · [`quant`](lean/TetraStereo/SmallQuant.lean#L42)

## SmallRegular

[`Scale.subsum`](lean/TetraStereo/SmallRegular.lean#L12) · [`mono`](lean/TetraStereo/SmallRegular.lean#L22) · [`laws`](lean/TetraStereo/SmallRegular.lean#L25) · [`left`](lean/TetraStereo/SmallRegular.lean#L37) · [`right`](lean/TetraStereo/SmallRegular.lean#L51) · [`table`](lean/TetraStereo/SmallRegular.lean#L64)

## SmallResidual

[`locate`](lean/TetraStereo/SmallResidual.lean#L12)

## SmallSample

[`laws`](lean/TetraStereo/SmallSample.lean#L19) · [`positive`](lean/TetraStereo/SmallSample.lean#L35) · [`example_values`](lean/TetraStereo/SmallSample.lean#L39)

## SmallScale

[`pos`](lean/TetraStereo/SmallScale.lean#L24) · [`one`](lean/TetraStereo/SmallScale.lean#L25) · [`power`](lean/TetraStereo/SmallScale.lean#L26) · [`mono`](lean/TetraStereo/SmallScale.lean#L28) · [`twice`](lean/TetraStereo/SmallScale.lean#L30) · [`product`](lean/TetraStereo/SmallScale.lean#L33) · [`summation`](lean/TetraStereo/SmallScale.lean#L38) · [`finbound`](lean/TetraStereo/SmallScale.lean#L41) · [`bump`](lean/TetraStereo/SmallScale.lean#L64) · [`join`](lean/TetraStereo/SmallScale.lean#L66) · [`diff`](lean/TetraStereo/SmallScale.lean#L69) · [`times`](lean/TetraStereo/SmallScale.lean#L72) · [`aggregate`](lean/TetraStereo/SmallScale.lean#L74)

## SmallSource

[`grid_from_coeffs`](lean/TetraStereo/SmallSource.lean#L20) · [`Scale.raw_lower`](lean/TetraStereo/SmallSource.lean#L33) · [`Source.basic`](lean/TetraStereo/SmallSource.lean#L39) · [`Source.grid`](lean/TetraStereo/SmallSource.lean#L50) · [`Source.pad`](lean/TetraStereo/SmallSource.lean#L56)

## SmallSpeed

[`Favored.mass`](lean/TetraStereo/SmallSpeed.lean#L15) · [`Rapid.controls`](lean/TetraStereo/SmallSpeed.lean#L50)

## SmallSplit

[`head_zero`](lean/TetraStereo/SmallSplit.lean#L34) · [`head_tail`](lean/TetraStereo/SmallSplit.lean#L39) · [`split_col_zero`](lean/TetraStereo/SmallSplit.lean#L49) · [`split_row_zero`](lean/TetraStereo/SmallSplit.lean#L60) · [`split_gap`](lean/TetraStereo/SmallSplit.lean#L72) · [`split_heads`](lean/TetraStereo/SmallSplit.lean#L82)

## SmallTable

[`mix_bits`](lean/TetraStereo/SmallTable.lean#L15) · [`split_bits`](lean/TetraStereo/SmallTable.lean#L45) · [`Bits.encode`](lean/TetraStereo/SmallTable.lean#L70)

## SmallTau

[`no_rat`](lean/TetraStereo/SmallTau.lean#L13) · [`tau`](lean/TetraStereo/SmallTau.lean#L27)

## SmallTrace

[`bound`](lean/TetraStereo/SmallTrace.lean#L23) · [`conjugates`](lean/TetraStereo/SmallTrace.lean#L42) · [`trace_power`](lean/TetraStereo/SmallTrace.lean#L49)

## SmallTrack

[`mono`](lean/TetraStereo/SmallTrack.lean#L25) · [`fixed`](lean/TetraStereo/SmallTrack.lean#L28) · [`zero`](lean/TetraStereo/SmallTrack.lean#L31) · [`neg`](lean/TetraStereo/SmallTrack.lean#L33) · [`add`](lean/TetraStereo/SmallTrack.lean#L36) · [`sub`](lean/TetraStereo/SmallTrack.lean#L42) · [`mul`](lean/TetraStereo/SmallTrack.lean#L45) · [`sum`](lean/TetraStereo/SmallTrack.lean#L61) · [`prod`](lean/TetraStereo/SmallTrack.lean#L73) · [`robust`](lean/TetraStereo/SmallTrack.lean#L83) · [`inv`](lean/TetraStereo/SmallTrack.lean#L95)

## SmallVander

[`Grid.nonzeroC`](lean/TetraStereo/SmallVander.lean#L12) · [`Grid.trace_bound`](lean/TetraStereo/SmallVander.lean#L19) · [`Grid.trace_denom`](lean/TetraStereo/SmallVander.lean#L25) · [`vandermonde_lower`](lean/TetraStereo/SmallVander.lean#L34)

## SmallVisible

[`seen_alpha`](lean/TetraStereo/SmallVisible.lean#L20) · [`seen_other`](lean/TetraStereo/SmallVisible.lean#L28)

## SpectralAttainment

[`Table.transposed`](lean/TetraStereo/SpectralAttainment.lean#L14) · [`Table.col`](lean/TetraStereo/SpectralAttainment.lean#L23) · [`Table.equalizes`](lean/TetraStereo/SpectralAttainment.lean#L47) · [`path_table`](lean/TetraStereo/SpectralAttainment.lean#L56) · [`binary_attainment`](lean/TetraStereo/SpectralAttainment.lean#L65)

## SpectralBinary

[`Binary.dual_ok`](lean/TetraStereo/SpectralBinary.lean#L28) · [`dual_eq`](lean/TetraStereo/SpectralBinary.lean#L32) · [`win_balance`](lean/TetraStereo/SpectralBinary.lean#L41) · [`normlaw`](lean/TetraStereo/SpectralBinary.lean#L51) · [`hasWin`](lean/TetraStereo/SpectralBinary.lean#L57) · [`val_positive`](lean/TetraStereo/SpectralBinary.lean#L71) · [`win_permutation`](lean/TetraStereo/SpectralBinary.lean#L87)

## SpectralDensity

[`Eigen.sub`](lean/TetraStereo/SpectralDensity.lean#L18) · [`SubEigen.upper`](lean/TetraStereo/SpectralDensity.lean#L35) · [`SubEigen.lower`](lean/TetraStereo/SpectralDensity.lean#L39) · [`SubEigen.slack_nonneg`](lean/TetraStereo/SpectralDensity.lean#L51) · [`slack_cost`](lean/TetraStereo/SpectralDensity.lean#L55) · [`Endpoint.half`](lean/TetraStereo/SpectralDensity.lean#L65) · [`threshold`](lean/TetraStereo/SpectralDensity.lean#L69) · [`sub_edges`](lean/TetraStereo/SpectralDensity.lean#L90)

## SpectralDisk

[`geom_mul`](lean/TetraStereo/SpectralDisk.lean#L34) · [`triangle_mul`](lean/TetraStereo/SpectralDisk.lean#L41) · [`path_identity`](lean/TetraStereo/SpectralDisk.lean#L48) · [`loop_identity`](lean/TetraStereo/SpectralDisk.lean#L53) · [`loop_expand`](lean/TetraStereo/SpectralDisk.lean#L58) · [`fejer`](lean/TetraStereo/SpectralDisk.lean#L63) · [`power_lip`](lean/TetraStereo/SpectralDisk.lean#L76) · [`decay`](lean/TetraStereo/SpectralDisk.lean#L93) · [`lacuna_small`](lean/TetraStereo/SpectralDisk.lean#L105) · [`lacuna_unique`](lean/TetraStereo/SpectralDisk.lean#L130) · [`lacuna_simple`](lean/TetraStereo/SpectralDisk.lean#L148)

## SpectralEndpoints

[`mass_zero`](lean/TetraStereo/SpectralEndpoints.lean#L16) · [`mass_step`](lean/TetraStereo/SpectralEndpoints.lean#L17) · [`mass_bounds`](lean/TetraStereo/SpectralEndpoints.lean#L21) · [`mass_strict`](lean/TetraStereo/SpectralEndpoints.lean#L30) · [`mass_alt`](lean/TetraStereo/SpectralEndpoints.lean#L40) · [`mass_sum`](lean/TetraStereo/SpectralEndpoints.lean#L45) · [`balance_path`](lean/TetraStereo/SpectralEndpoints.lean#L51) · [`balance_loop`](lean/TetraStereo/SpectralEndpoints.lean#L58) · [`radius_degree`](lean/TetraStereo/SpectralEndpoints.lean#L63) · [`endpoint_degree`](lean/TetraStereo/SpectralEndpoints.lean#L95) · [`endpoint_complex_unique`](lean/TetraStereo/SpectralEndpoints.lean#L108) · [`continuous_balance`](lean/TetraStereo/SpectralEndpoints.lean#L149) · [`endpoint_exists`](lean/TetraStereo/SpectralEndpoints.lean#L159) · [`same_root`](lean/TetraStereo/SpectralEndpoints.lean#L184) · [`balance_pos`](lean/TetraStereo/SpectralEndpoints.lean#L201) · [`balance_difference`](lean/TetraStereo/SpectralEndpoints.lean#L212) · [`parity`](lean/TetraStereo/SpectralEndpoints.lean#L219)

## SpectralExtremal

[`above_path`](lean/TetraStereo/SpectralExtremal.lean#L12) · [`winner_size`](lean/TetraStereo/SpectralExtremal.lean#L31) · [`unique_max`](lean/TetraStereo/SpectralExtremal.lean#L36) · [`extremal`](lean/TetraStereo/SpectralExtremal.lean#L70) · [`attainment`](lean/TetraStereo/SpectralExtremal.lean#L89)

## SpectralGame

[`inv_degree`](lean/TetraStereo/SpectralGame.lean#L13) · [`dual_degree`](lean/TetraStereo/SpectralGame.lean#L22) · [`law_rigid`](lean/TetraStereo/SpectralGame.lean#L31) · [`binary_lower`](lean/TetraStereo/SpectralGame.lean#L52) · [`binary_bounds`](lean/TetraStereo/SpectralGame.lean#L84)

## SpectralGraph

[`col_mem`](lean/TetraStereo/SpectralGraph.lean#L18) · [`deg_le_rank`](lean/TetraStereo/SpectralGraph.lean#L26) · [`Eigen.li`](lean/TetraStereo/SpectralGraph.lean#L65) · [`Eigen.active_card`](lean/TetraStereo/SpectralGraph.lean#L75) · [`cost_lower`](lean/TetraStereo/SpectralGraph.lean#L94) · [`row_bound`](lean/TetraStereo/SpectralGraph.lean#L114) · [`Eigen.row_card`](lean/TetraStereo/SpectralGraph.lean#L133)

## SpectralHistory

[`respond_tail`](lean/TetraStereo/SpectralHistory.lean#L22) · [`tail_stage`](lean/TetraStereo/SpectralHistory.lean#L26) · [`response_limit`](lean/TetraStereo/SpectralHistory.lean#L34) · [`baseline`](lean/TetraStereo/SpectralHistory.lean#L64) · [`secure_start`](lean/TetraStereo/SpectralHistory.lean#L77) · [`secure_tail`](lean/TetraStereo/SpectralHistory.lean#L96)

## SpectralIrreducible

[`prod_gt_one`](lean/TetraStereo/SpectralIrreducible.lean#L11) · [`small_root`](lean/TetraStereo/SpectralIrreducible.lean#L26) · [`sparse_eval`](lean/TetraStereo/SpectralIrreducible.lean#L58) · [`sparse_deriv`](lean/TetraStereo/SpectralIrreducible.lean#L62) · [`irreducible_test`](lean/TetraStereo/SpectralIrreducible.lean#L69) · [`geom_map`](lean/TetraStereo/SpectralIrreducible.lean#L98) · [`triangle_map`](lean/TetraStereo/SpectralIrreducible.lean#L104) · [`path_eval`](lean/TetraStereo/SpectralIrreducible.lean#L110) · [`loop_eval`](lean/TetraStereo/SpectralIrreducible.lean#L116) · [`path_degree`](lean/TetraStereo/SpectralIrreducible.lean#L121) · [`loop_degree`](lean/TetraStereo/SpectralIrreducible.lean#L136) · [`negative_real`](lean/TetraStereo/SpectralIrreducible.lean#L150) · [`path_left`](lean/TetraStereo/SpectralIrreducible.lean#L160) · [`geom_bound`](lean/TetraStereo/SpectralIrreducible.lean#L166) · [`loop_left`](lean/TetraStereo/SpectralIrreducible.lean#L175) · [`path_irr`](lean/TetraStereo/SpectralIrreducible.lean#L199) · [`loop_irr`](lean/TetraStereo/SpectralIrreducible.lean#L207) · [`primitive_of_one`](lean/TetraStereo/SpectralIrreducible.lean#L217) · [`path_irr_rat`](lean/TetraStereo/SpectralIrreducible.lean#L222) · [`loop_irr_rat`](lean/TetraStereo/SpectralIrreducible.lean#L226)

## SpectralLimit

[`all_subtype`](lean/TetraStereo/SpectralLimit.lean#L13) · [`limit_equalizers`](lean/TetraStereo/SpectralLimit.lean#L23) · [`full_play`](lean/TetraStereo/SpectralLimit.lean#L51) · [`binary_extremal`](lean/TetraStereo/SpectralLimit.lean#L68)

## SpectralMatrix

[`mask_map`](lean/TetraStereo/SpectralMatrix.lean#L18) · [`mask_root`](lean/TetraStereo/SpectralMatrix.lean#L24) · [`mask_irr_iff`](lean/TetraStereo/SpectralMatrix.lean#L45) · [`Shape.root`](lean/TetraStereo/SpectralMatrix.lean#L58) · [`Shape.charpoly`](lean/TetraStereo/SpectralMatrix.lean#L66) · [`Endpoint.pisot`](lean/TetraStereo/SpectralMatrix.lean#L77)

## SpectralPath

[`eigen_step`](lean/TetraStereo/SpectralPath.lean#L20) · [`delta_codes`](lean/TetraStereo/SpectralPath.lean#L42) · [`code_unique`](lean/TetraStereo/SpectralPath.lean#L63) · [`code_exists`](lean/TetraStereo/SpectralPath.lean#L74) · [`code_shape`](lean/TetraStereo/SpectralPath.lean#L140) · [`rigid`](lean/TetraStereo/SpectralPath.lean#L198)

## SpectralPisot

[`equation_map`](lean/TetraStereo/SpectralPisot.lean#L15) · [`Endpoint.integral`](lean/TetraStereo/SpectralPisot.lean#L19) · [`Endpoint.other`](lean/TetraStereo/SpectralPisot.lean#L25)

## SpectralPlay

[`turn_stage`](lean/TetraStereo/SpectralPlay.lean#L22) · [`secure_play`](lean/TetraStereo/SpectralPlay.lean#L37) · [`optimal_history`](lean/TetraStereo/SpectralPlay.lean#L51)

## SpectralRealization

[`Endpoint.weight_pos`](lean/TetraStereo/SpectralRealization.lean#L15) · [`Endpoint.weight_sum`](lean/TetraStereo/SpectralRealization.lean#L23) · [`Shape.law`](lean/TetraStereo/SpectralRealization.lean#L47) · [`Law.eigen`](lean/TetraStereo/SpectralRealization.lean#L79) · [`Shape.no_loop`](lean/TetraStereo/SpectralRealization.lean#L92) · [`canonical_shape`](lean/TetraStereo/SpectralRealization.lean#L104) · [`canonical_diagonal`](lean/TetraStereo/SpectralRealization.lean#L107)

## SpectralTwoCarry

[`pack_carry`](lean/TetraStereo/SpectralTwoCarry.lean#L22) · [`pack_digits`](lean/TetraStereo/SpectralTwoCarry.lean#L44) · [`bounded_sum`](lean/TetraStereo/SpectralTwoCarry.lean#L63) · [`pack_zero`](lean/TetraStereo/SpectralTwoCarry.lean#L73)

## SpectralTwoCover

[`Cover.balanced_ones`](lean/TetraStereo/SpectralTwoCover.lean#L26) · [`Balanced.units`](lean/TetraStereo/SpectralTwoCover.lean#L103) · [`Cover.ray_table`](lean/TetraStereo/SpectralTwoCover.lean#L130)

## SpectralTwoExamples

[`diff_eq`](lean/TetraStereo/SpectralTwoExamples.lean#L27) · [`row_eq`](lean/TetraStereo/SpectralTwoExamples.lean#L34) · [`base_kernel`](lean/TetraStereo/SpectralTwoExamples.lean#L40) · [`base_frame`](lean/TetraStereo/SpectralTwoExamples.lean#L71) · [`row_order`](lean/TetraStereo/SpectralTwoExamples.lean#L91) · [`base_strict`](lean/TetraStereo/SpectralTwoExamples.lean#L129)

## SpectralTwoFrame

[`rowPack_eval`](lean/TetraStereo/SpectralTwoFrame.lean#L32) · [`weighted_score`](lean/TetraStereo/SpectralTwoFrame.lean#L43) · [`Frame.zero`](lean/TetraStereo/SpectralTwoFrame.lean#L49) · [`pack_error`](lean/TetraStereo/SpectralTwoFrame.lean#L82) · [`Frame.error`](lean/TetraStereo/SpectralTwoFrame.lean#L112)

## SpectralTwoOutside

[`mixed_priority`](lean/TetraStereo/SpectralTwoOutside.lean#L10) · [`outside_order`](lean/TetraStereo/SpectralTwoOutside.lean#L45) · [`outside_kills`](lean/TetraStereo/SpectralTwoOutside.lean#L57) · [`table_bound`](lean/TetraStereo/SpectralTwoOutside.lean#L79) · [`adjust_height`](lean/TetraStereo/SpectralTwoOutside.lean#L84) · [`cover_support`](lean/TetraStereo/SpectralTwoOutside.lean#L93) · [`cover_external`](lean/TetraStereo/SpectralTwoOutside.lean#L106)

## SpectralTwoPacking

[`isolates.center`](lean/TetraStereo/SpectralTwoPacking.lean#L34) · [`digit_bound`](lean/TetraStereo/SpectralTwoPacking.lean#L46) · [`pert_valid`](lean/TetraStereo/SpectralTwoPacking.lean#L50) · [`pert_off`](lean/TetraStereo/SpectralTwoPacking.lean#L68) · [`pert_score`](lean/TetraStereo/SpectralTwoPacking.lean#L80) · [`separates`](lean/TetraStereo/SpectralTwoPacking.lean#L86) · [`box_bound`](lean/TetraStereo/SpectralTwoPacking.lean#L107) · [`quotient_unique`](lean/TetraStereo/SpectralTwoPacking.lean#L116) · [`price`](lean/TetraStereo/SpectralTwoPacking.lean#L127) · [`linear`](lean/TetraStereo/SpectralTwoPacking.lean#L154)

## SpectralTwoPrice

[`adjust_eval`](lean/TetraStereo/SpectralTwoPrice.lean#L17) · [`priority_sign`](lean/TetraStereo/SpectralTwoPrice.lean#L21) · [`priority`](lean/TetraStereo/SpectralTwoPrice.lean#L29) · [`pair_priority`](lean/TetraStereo/SpectralTwoPrice.lean#L61) · [`pair_order`](lean/TetraStereo/SpectralTwoPrice.lean#L86) · [`realize_pair`](lean/TetraStereo/SpectralTwoPrice.lean#L95)

## SpectralTwoRadix

[`radix`](lean/TetraStereo/SpectralTwoRadix.lean#L13) · [`coarse_eval`](lean/TetraStereo/SpectralTwoRadix.lean#L36) · [`coord_le`](lean/TetraStereo/SpectralTwoRadix.lean#L41) · [`coarse_zero`](lean/TetraStereo/SpectralTwoRadix.lean#L44) · [`coarse_signed`](lean/TetraStereo/SpectralTwoRadix.lean#L69) · [`coarse_anchor`](lean/TetraStereo/SpectralTwoRadix.lean#L76) · [`coarse_bound`](lean/TetraStereo/SpectralTwoRadix.lean#L108)

## SpectralTwoSharp

[`isolates.signs`](lean/TetraStereo/SpectralTwoSharp.lean#L10) · [`isolates.favorable`](lean/TetraStereo/SpectralTwoSharp.lean#L51) · [`quadratic_witness`](lean/TetraStereo/SpectralTwoSharp.lean#L59) · [`fractional_kernel`](lean/TetraStereo/SpectralTwoSharp.lean#L83)

## SpectralTwoSpectrum

[`price_scaled`](lean/TetraStereo/SpectralTwoSpectrum.lean#L12) · [`bound_exists`](lean/TetraStereo/SpectralTwoSpectrum.lean#L40) · [`bounded.scores`](lean/TetraStereo/SpectralTwoSpectrum.lean#L48) · [`Frame.square`](lean/TetraStereo/SpectralTwoSpectrum.lean#L59) · [`rational_exponents`](lean/TetraStereo/SpectralTwoSpectrum.lean#L98)

## SpectralTwoUpper

[`respects.trans`](lean/TetraStereo/SpectralTwoUpper.lean#L19) · [`respects_error`](lean/TetraStereo/SpectralTwoUpper.lean#L22) · [`respects_adjust`](lean/TetraStereo/SpectralTwoUpper.lean#L33) · [`priorities_pos`](lean/TetraStereo/SpectralTwoUpper.lean#L51) · [`priorities_inj`](lean/TetraStereo/SpectralTwoUpper.lean#L55) · [`base_exists`](lean/TetraStereo/SpectralTwoUpper.lean#L58) · [`Frame.bound`](lean/TetraStereo/SpectralTwoUpper.lean#L81) · [`Frame.upper_price`](lean/TetraStereo/SpectralTwoUpper.lean#L111)

## SpectralTwoWeak

[`WeakCertificate.strict_shift`](lean/TetraStereo/SpectralTwoWeak.lean#L20) · [`WeakCertificate.off`](lean/TetraStereo/SpectralTwoWeak.lean#L51) · [`onray_score`](lean/TetraStereo/SpectralTwoWeak.lean#L71) · [`WeakCertificate.linear`](lean/TetraStereo/SpectralTwoWeak.lean#L87)

## SpectralUniform

[`stage_average`](lean/TetraStereo/SpectralUniform.lean#L19) · [`UniformRow.max`](lean/TetraStereo/SpectralUniform.lean#L25) · [`UniformCol.min`](lean/TetraStereo/SpectralUniform.lean#L33) · [`uniform_exists`](lean/TetraStereo/SpectralUniform.lean#L41) · [`uniform_unique`](lean/TetraStereo/SpectralUniform.lean#L66) · [`both_endpoints`](lean/TetraStereo/SpectralUniform.lean#L77)

## SpectralUnique

[`signed_independent`](lean/TetraStereo/SpectralUnique.lean#L14) · [`row_unique`](lean/TetraStereo/SpectralUnique.lean#L39) · [`tight_row`](lean/TetraStereo/SpectralUnique.lean#L79)

## SynthesisActual

[`concrete`](lean/TetraStereo/SynthesisActual.lean#L20) · [`loss_identity`](lean/TetraStereo/SynthesisActual.lean#L63)

## SynthesisBlocks

[`mem_moved`](lean/TetraStereo/SynthesisBlocks.lean#L22) · [`moved_wins`](lean/TetraStereo/SynthesisBlocks.lean#L26) · [`moved_defeats`](lean/TetraStereo/SynthesisBlocks.lean#L32) · [`moved_counts`](lean/TetraStereo/SynthesisBlocks.lean#L41) · [`moved_joint`](lean/TetraStereo/SynthesisBlocks.lean#L54)

## SynthesisBudget

[`possible_iff`](lean/TetraStereo/SynthesisBudget.lean#L15) · [`positive_iff`](lean/TetraStereo/SynthesisBudget.lean#L20) · [`price_eq`](lean/TetraStereo/SynthesisBudget.lean#L25) · [`automatic`](lean/TetraStereo/SynthesisBudget.lean#L36)

## SynthesisCost

[`extra_power`](lean/TetraStereo/SynthesisCost.lean#L14) · [`unique_leading`](lean/TetraStereo/SynthesisCost.lean#L22) · [`necessary`](lean/TetraStereo/SynthesisCost.lean#L33) · [`spectrum`](lean/TetraStereo/SynthesisCost.lean#L55)

## SynthesisGames

[`saddle_bounds`](lean/TetraStereo/SynthesisGames.lean#L13) · [`limits`](lean/TetraStereo/SynthesisGames.lean#L38) · [`limit_spectrum`](lean/TetraStereo/SynthesisGames.lean#L46)

## SynthesisLeading

[`relax`](lean/TetraStereo/SynthesisLeading.lean#L18) · [`scaled_law`](lean/TetraStereo/SynthesisLeading.lean#L41) · [`code_certificates`](lean/TetraStereo/SynthesisLeading.lean#L64)

## SynthesisPayoff

[`joint_mass_bound`](lean/TetraStereo/SynthesisPayoff.lean#L13) · [`rewardAt_bound`](lean/TetraStereo/SynthesisPayoff.lean#L23) · [`rewardAt_summable`](lean/TetraStereo/SynthesisPayoff.lean#L39) · [`stage_terminal`](lean/TetraStereo/SynthesisPayoff.lean#L52) · [`mass_limit`](lean/TetraStereo/SynthesisPayoff.lean#L59) · [`Control.stop`](lean/TetraStereo/SynthesisPayoff.lean#L65)

## SynthesisPlay

[`Realizes.controls`](lean/TetraStereo/SynthesisPlay.lean#L14) · [`Realizes.equations`](lean/TetraStereo/SynthesisPlay.lean#L32) · [`Realizes.right`](lean/TetraStereo/SynthesisPlay.lean#L49)

## SynthesisProduct

[`product_plan`](lean/TetraStereo/SynthesisProduct.lean#L19) · [`product_realization`](lean/TetraStereo/SynthesisProduct.lean#L46)

## SynthesisRescale

[`changed_gap`](lean/TetraStereo/SynthesisRescale.lean#L19) · [`changed_stage`](lean/TetraStereo/SynthesisRescale.lean#L24) · [`changed_limits`](lean/TetraStereo/SynthesisRescale.lean#L44) · [`changed_eq`](lean/TetraStereo/SynthesisRescale.lean#L55) · [`changed_field`](lean/TetraStereo/SynthesisRescale.lean#L62) · [`changed_secure`](lean/TetraStereo/SynthesisRescale.lean#L75)

## SynthesisSecurity

[`average_terminal`](lean/TetraStereo/SynthesisSecurity.lean#L17) · [`live_stage`](lean/TetraStereo/SynthesisSecurity.lean#L22) · [`live_terminal`](lean/TetraStereo/SynthesisSecurity.lean#L40) · [`Plays.optimal`](lean/TetraStereo/SynthesisSecurity.lean#L56) · [`Realizes.optimal`](lean/TetraStereo/SynthesisSecurity.lean#L98) · [`TwoReward.optimal`](lean/TetraStereo/SynthesisSecurity.lean#L101)

## SynthesisSimultaneous

[`exact_cost`](lean/TetraStereo/SynthesisSimultaneous.lean#L31) · [`both`](lean/TetraStereo/SynthesisSimultaneous.lean#L63)

## SynthesisSpectrum

[`higher`](lean/TetraStereo/SynthesisSpectrum.lean#L16) · [`LeadingAt.forced`](lean/TetraStereo/SynthesisSpectrum.lean#L34) · [`real_spectrum`](lean/TetraStereo/SynthesisSpectrum.lean#L58)

## SynthesisTarget

[`changed_control`](lean/TetraStereo/SynthesisTarget.lean#L15) · [`change`](lean/TetraStereo/SynthesisTarget.lean#L46) · [`two_reward_game`](lean/TetraStereo/SynthesisTarget.lean#L69)

## SynthesisTerminal

[`hit_eq`](lean/TetraStereo/SynthesisTerminal.lean#L24) · [`rewardAt_eq`](lean/TetraStereo/SynthesisTerminal.lean#L41) · [`hit_sum`](lean/TetraStereo/SynthesisTerminal.lean#L53) · [`hit_nonneg`](lean/TetraStereo/SynthesisTerminal.lean#L59) · [`survival_nonneg`](lean/TetraStereo/SynthesisTerminal.lean#L76) · [`hit_summable`](lean/TetraStereo/SynthesisTerminal.lean#L88)

## SynthesisThreshold

[`transport`](lean/TetraStereo/SynthesisThreshold.lean#L14) · [`global_cut`](lean/TetraStereo/SynthesisThreshold.lean#L23) · [`from_local`](lean/TetraStereo/SynthesisThreshold.lean#L37)

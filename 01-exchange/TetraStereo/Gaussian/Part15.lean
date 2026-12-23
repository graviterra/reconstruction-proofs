module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.MonotoneConvergence
public import TetraStereo.Gaussian.Part12
public import TetraStereo.Gaussian.Part14

@[expose] public section

section RealDegreeProfile

/-!
# Graviterra — the right derivative of a real column profile

The right derivative is an increasing right-continuous function, bounded
between zero and one. It vanishes strictly below one, leaving room for an
atom at one. Its Stieltjes measure is therefore a subprobability.
-/

noncomputable section
namespace Graviterra.RealDegree

open Set Filter Function MeasureTheory
open scoped Topology

structure Profile (f : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ univ f
  mono : Monotone f
  bound : ∀ x y, x ≤ y → f y - f x ≤ y - x
  vanish : ∀ x, x ≤ 1 → f x = 0

def right (f : ℝ → ℝ) (x : ℝ) := derivWithin f (Ioi x) x

namespace Profile
variable {f : ℝ → ℝ} (h : Profile f)
include h

theorem continuous : Continuous f := by
  suffices LipschitzWith 1 f from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total x y with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.mono e)),abs_of_nonpos (sub_nonpos.mpr e),
      neg_sub,neg_sub]
    exact h.bound _ _ e
  rw [abs_of_nonneg (sub_nonneg.mpr (h.mono e)),abs_of_nonneg (sub_nonneg.mpr e)]
  exact h.bound _ _ e

theorem increasing : Monotone (right f) :=
  fun _ _ e => h.convex.monotoneOn_rightDeriv (by simp) (by simp) e

theorem derivative (x : ℝ) : HasDerivWithinAt f (right f x) (Ioi x) x :=
  h.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

theorem slopes (x : ℝ) : Tendsto (slope f x) (𝓝[>] x) (𝓝 (right f x)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (h.derivative x)

theorem secant {x y : ℝ} (e : x < y) : right f x ≤ slope f x y :=
  h.convex.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) e

def cdf : StieltjesFunction ℝ := h.increasing.stieltjesFunction

/-- A fixed longer secant bounds the derivative at nearby points on the
right. Then let its own endpoint decrease to the point under study. -/
theorem cdf_eq (x : ℝ) : h.cdf x = right f x := by
  refine le_antisymm ?_ (h.increasing.le_rightLim le_rfl)
  apply ge_of_tendsto (h.slopes x)
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  have t : Tendsto (fun z => slope f z y) (𝓝[>] x) (𝓝 (slope f x y)) := by
    simp only [slope_def_field]
    exact ((tendsto_const_nhds.sub (h.continuous.tendsto x)).div
      (tendsto_const_nhds.sub tendsto_id) (sub_ne_zero.mpr hy.ne')).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
    with z (xz : x < z) (zy : z < y)
  exact (h.increasing.rightLim_le xz).trans (h.secant zy)

theorem nonneg (x : ℝ) : 0 ≤ h.cdf x := by
  rw [h.cdf_eq]
  apply ge_of_tendsto (h.slopes x)
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (h.mono hy.le)) (sub_nonneg.mpr hy.le)

theorem upper (x : ℝ) : h.cdf x ≤ 1 := by
  rw [h.cdf_eq]
  have e := lt_add_one x
  refine (h.secant e).trans ?_
  rw [slope_def_field,div_le_one (sub_pos.mpr e)]
  exact h.bound _ _ e.le

theorem zero {x : ℝ} (e : x < 1) : h.cdf x = 0 := by
  refine le_antisymm ?_ (h.nonneg x)
  rw [h.cdf_eq]
  refine (h.secant e).trans ?_
  rw [slope_def_field,h.vanish 1 le_rfl,h.vanish x e.le,sub_self,zero_div]

theorem bottom : Tendsto h.cdf atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_lt_atBot 1).mono (fun _ e => (h.zero e).symm))

theorem support : h.cdf.measure (Iio 1) = 0 := by
  have t : Tendsto h.cdf (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (e : x < 1) using (h.zero e).symm)
  rw [h.cdf.measure_Iio h.bottom,tendsto_nhds_unique (h.cdf.mono.tendsto_leftLim 1) t,
    sub_self,ENNReal.ofReal_zero]

theorem total : h.cdf.measure univ ≤ 1 := by
  have t := tendsto_atTop_ciSup h.cdf.mono (show BddAbove (range h.cdf) from
    ⟨1,by rintro _ ⟨x,rfl⟩; exact h.upper x⟩)
  rw [h.cdf.measure_univ h.bottom t,sub_zero,ENNReal.ofReal_le_one]
  exact ciSup_le h.upper

theorem distribution (x : ℝ) : h.cdf.measure.real (Iic x) = right f x := by
  rw [measureReal_def,h.cdf.measure_Iic h.bottom,sub_zero,ENNReal.toReal_ofReal (h.nonneg x),
    h.cdf_eq]

#print axioms cdf_eq
#print axioms support
#print axioms total
#print axioms distribution

end Profile
end Graviterra.RealDegree
end

end RealDegreeProfile

section RealDegreeKernel

/-!
# Graviterra — recovering a measure from its positive-part transform

Right increments of each integrand, divided by the step, lie in [0,1].
Their pointwise limit includes the atom at the base of the increment.
Dominated convergence therefore recovers the closed left ray.
-/

noncomputable section
namespace Graviterra.RealDegree

open Set Filter MeasureTheory
open scoped Topology

def hinge (x d : ℝ) := max (x-d) 0

def transform (μ : Measure ℝ) (x : ℝ) := ∫ d, hinge x d ∂μ

structure Represents (μ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  support : μ (Iio 1) = 0
  total : μ univ ≤ 1
  formula : ∀ x, f x = ∫ d, max (x-d) 0 ∂μ

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem Represents.finite (r : Represents μ f) : IsFiniteMeasure μ :=
  ⟨r.total.trans_lt ENNReal.one_lt_top⟩

theorem supported (s : μ (Iio 1) = 0) : ∀ᵐ d ∂μ, 1 ≤ d := by
  rw [ae_iff]
  simpa only [not_le] using! s

theorem hinge_continuous (x : ℝ) : Continuous (hinge x) :=
  (continuous_const.sub continuous_id).max continuous_const

theorem difference {x y : ℝ} (h : x ≤ y) (d : ℝ) :
    0 ≤ hinge y d - hinge x d ∧ hinge y d - hinge x d ≤ y-x := by
  unfold hinge
  constructor
  · exact sub_nonneg.mpr (max_le_max (sub_le_sub_right h d) le_rfl)
  apply sub_le_iff_le_add.mpr
  exact max_le (by linarith only [le_max_left (x-d) 0])
    (add_nonneg (sub_nonneg.mpr h) (le_max_right _ _))

theorem zero (s : μ (Iio 1) = 0) {x : ℝ} (hx : x ≤ 1) : transform μ x = 0 := by
  unfold transform
  refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero _ _)
  filter_upwards [supported s] with d hd using max_eq_right (sub_nonpos.mpr (hx.trans hd))

theorem quotient_limit (x d : ℝ) :
    Tendsto (fun y => (hinge y d - hinge x d) / (y-x)) (𝓝[>] x)
      (𝓝 ((Iic x).indicator (1 : ℝ → ℝ) d)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : d ≤ x
  · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    rw [Set.indicator_of_mem (show d ∈ Iic x from h),Pi.one_apply,hinge,hinge,
      max_eq_left (sub_nonneg.mpr (h.trans hy.le)),max_eq_left (sub_nonneg.mpr h),
      sub_sub_sub_cancel_right,div_self (sub_ne_zero.mpr hy.ne')]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))]
    with y (hy : y < d)
  rw [Set.indicator_of_notMem (show d ∉ Iic x from h),hinge,hinge,
    max_eq_right (sub_nonpos.mpr hy.le),max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),
    sub_zero,zero_div]

variable [IsFiniteMeasure μ] (s : μ (Iio 1) = 0)
include s

theorem integrable (x : ℝ) : Integrable (hinge x) μ := by
  apply (integrable_const (hinge x 1)).mono' (hinge_continuous x).aestronglyMeasurable
  filter_upwards [supported s] with d hd
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ hinge x d from le_max_right _ _)]
  exact max_le_max (sub_le_sub_left hd x) le_rfl

theorem continuous : Continuous (transform μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_integral_filter_of_dominated_convergence (F := hinge) (f := hinge x)
    (fun _ => hinge (x+1) 1) (Eventually.of_forall fun y =>
      (hinge_continuous y).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [gt_mem_nhds (lt_add_one x)] with y hy
    filter_upwards [supported s] with d hd
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ hinge y d from le_max_right _ _)]
    exact max_le_max (sub_le_sub hy.le hd) le_rfl
  exact Eventually.of_forall fun d =>
    ((continuous_id.sub continuous_const).max continuous_const).tendsto x

theorem derivative (x : ℝ) :
    HasDerivWithinAt (transform μ) (μ.real (Iic x)) (Ioi x) x := by
  let q := fun (y d : ℝ) => (hinge y d - hinge x d) / (y-x)
  have t : Tendsto (fun y => ∫ d, q y d ∂μ) (𝓝[>] x)
      (𝓝 (∫ d, (Iic x).indicator (1 : ℝ → ℝ) d ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) (Eventually.of_forall (quotient_limit x))
    · exact Eventually.of_forall fun y =>
        (((hinge_continuous y).sub (hinge_continuous x)).div_const _).aestronglyMeasurable
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    refine Eventually.of_forall fun d => ?_
    obtain ⟨a,b⟩ := difference hy.le d
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg a (sub_nonneg.mpr hy.le))]
    exact (div_le_one (sub_pos.mpr hy)).mpr b
  rw [integral_indicator_one measurableSet_Iic] at t
  apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr
  apply t.congr'
  refine Eventually.of_forall fun y => ?_
  rw [slope_def_field]
  unfold q transform
  simp only [integral_div,integral_sub (integrable s y) (integrable s x)]

#print axioms zero
#print axioms quotient_limit
#print axioms integrable
#print axioms continuous
#print axioms derivative

end Graviterra.RealDegree
end

end RealDegreeKernel

section RealDegree

/-!
# Graviterra — unique real degree measure of a convex profile

The subprobability on the real line is supported on [1,∞). Its mass
on each closed left ray is the profile's right derivative. The remaining
probability is assigned to the point at infinity.
-/

noncomputable section
namespace Graviterra.RealDegree
open MeasureTheory Set

variable {μ ν : Measure ℝ} {f : ℝ → ℝ}

theorem Represents.cumulative (h : Represents μ f) (x : ℝ) :
    μ.real (Iic x) = right f x := by
  let _ := h.finite
  have e : f = transform μ := funext h.formula
  rw [e]
  exact ((derivative h.support x).derivWithin (uniqueDiffWithinAt_Ioi x)).symm

theorem Represents.unique (h : Represents μ f) (k : Represents ν f) : μ = ν := by
  let _ := h.finite
  let _ := k.finite
  apply Measure.ext_of_Iic
  intro x
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic x)),
    ← ENNReal.ofReal_toReal (measure_ne_top ν (Iic x))]
  exact congrArg ENNReal.ofReal ((h.cumulative x).trans (k.cumulative x).symm)

theorem Profile.represents (h : Profile f) : Represents h.cdf.measure f := by
  let : IsFiniteMeasure h.cdf.measure := ⟨h.total.trans_lt ENNReal.one_lt_top⟩
  refine ⟨h.support,h.total,?_⟩
  intro x
  change f x = transform h.cdf.measure x
  rcases le_total x 1 with a|a
  · exact (h.vanish _ a).trans (RealDegree.zero h.support a).symm
  refine eq_of_has_deriv_right_eq (a := 1) (b := x) (f' := right f)
    (fun y _ => (h.derivative y).Ici_of_Ioi) ?_ h.continuous.continuousOn
    (RealDegree.continuous h.support).continuousOn
    ((h.vanish _ le_rfl).trans (RealDegree.zero h.support le_rfl).symm) x ⟨a,le_rfl⟩
  intro y _
  rw [← h.distribution y]
  exact (RealDegree.derivative h.support y).Ici_of_Ioi

theorem Profile.representation (h : Profile f) : ∃! μ : Measure ℝ, Represents μ f :=
  ⟨_,h.represents,fun _ k => k.unique h.represents⟩

#print axioms Represents.cumulative
#print axioms Represents.unique
#print axioms Profile.represents
#print axioms Profile.representation

end Graviterra.RealDegree
end

end RealDegree

section ScalarRealMeasure

/-!
# Graviterra — the real degree law of an operator

The measure on [1,∞) is read off from optimal old observations.
Missing mass is assigned to infinity. The positive-part transform at
integer lengths equals the original maximum column defect.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable MeasureTheory RealDegree

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J]
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

omit [Fintype J] in
theorem profit_one (P : Set (Index (n+1) J → Space S)) :
    profit X 1 P = gain X P := by
  simp [profit,charge,blend,gain]

include hd cl keep

theorem profile : RealDegree.Profile (curve D X) :=
  ⟨curve_convex hd cl keep,monotone hd cl keep,lip hd cl keep,vanish hd cl keep⟩

theorem exists_unique : ∃! μ : Measure ℝ, Represents μ (curve D X) :=
  (profile hd cl keep).representation

def law (D : Old (Space S)) (X : Space S →+ Space S)
    (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (keep : Preserves D X) : Measure ℝ :=
  (profile hd cl keep).cdf.measure

theorem real_law : Represents (law D X hd cl keep) (curve D X) :=
  (profile hd cl keep).represents

theorem cumulative (x : ℝ) : (law D X hd cl keep).real (Iic x) = right (curve D X) x :=
  (real_law hd cl keep).cumulative x

variable [Module ℚ (Space S)] (l : WithLinear D ℚ)
include l hx

theorem integer (n : ℕ) : curve D X ((n:ℝ)+1) = potential D X n := by
  cases n with
  | zero =>
    rw [potential_zero hd cl l hx]
    exact vanish hd cl keep _ (by norm_num)
  | succ n =>
    have h : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    rw [Nat.cast_succ]
    apply le_antisymm
    · apply (upper_iff hd cl hx keep h).mpr
      intro P hp
      rw [profit_one]
      exact le_potential hd cl l hx hp
    obtain ⟨P,hp,e,_⟩ := maximizer hd cl l hx (n+1)
    rw [← e,← profit_one]
    exact test_le hd cl hx keep h hp

theorem sample (n : ℕ) :
    curve D X ((n:ℝ)+1) = (distribution hd cl l hx keep).transform n := by
  rw [representation hd cl l hx keep,integer hd cl hx keep l]

#print axioms profit_one
#print axioms profile
#print axioms exists_unique
#print axioms real_law
#print axioms cumulative
#print axioms integer
#print axioms sample

end Graviterra.ScalarIteration.History
end

end ScalarRealMeasure

section ScalarRealWidth

/-!
# Graviterra — arbitrary widths at fractional lengths

Projection of a lane may increase the size of the terminal fibre
relative to its image. The sign of the discount makes this a valid
upper bound. No additional initial coordinates improve the per-input
optimum.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J] {t : ℝ} {P : Set (Index (n+1) J → Space S)}

theorem discounted (hp : (ambient S).alg.has P) :
    profit X t P = ((n:ℝ)+1+t)*rank (list X P) + (1-t)*rank (fibre P) - rank P := by
  have eq : rank P = rank (select prev '' P) + rank (fibre P) :=
    nullity (ranks S) (select_has (ambient S).alg prev) hp
  rw [profit,charge_eq t hp,eq]
  ring

theorem fibre_lane (j : J) (hp : (ambient S).alg.has P) :
    rank (fibre P) ≤ rank (fibre (select (lane j) '' P)) +
      rank (fibre (part (select (lane j)) P)) := by
  have f := select_has (ambient S).alg (lane (n := n+1) j)
  have a : select (lane j) '' fibre P ⊆ fibre (select (lane j) '' P) := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv.1,rfl⟩,funext fun p => congrFun hv.2 (p.1,j)⟩
  have b : part (select (lane j)) (fibre P) = fibre (part (select (lane j)) P) := by
    ext v
    exact and_right_comm
  have e : rank (fibre P) = rank (select (lane j) '' fibre P) +
      rank (part (select (lane j)) (fibre P)) := nullity (ranks S) f (fibre_has hp)
  rw [e,b]
  exact add_le_add (mono (ranks S) (image_has f (fibre_has hp)) (fibre_has (image_has f hp)) a) le_rfl

variable (hx : (ambient S).alg.has (ScalarTerms.graph X)) (ht : t ∈ Icc (0:ℝ) 1)
include hx ht

theorem lane_profit (hp : (ambient S).alg.has P) (j : J) :
    profit X t P ≤ profit X t (select (lane j) '' P) + profit X t (part (select (lane j)) P) := by
  have f := select_has (ambient S).alg (lane (n := n+1) j)
  have b : part (select (lane j)) (list X P) = list X (part (select (lane j)) P) := by
    ext v
    exact and_right_comm
  have c : rank (select (lane j) '' list X P) ≤ rank (list X (select (lane j) '' P)) :=
    mono (ranks S) (image_has f (labeled hx hp))
      (labeled hx (image_has f hp)) (lane_subset j)
  have d : rank (list X P) = rank (select (lane j) '' list X P) +
      rank (part (select (lane j)) (list X P)) := nullity (ranks S) f (labeled hx hp)
  have e : rank P = rank (select (lane j) '' P) + rank (part (select (lane j)) P) :=
    nullity (ranks S) f hp
  rw [discounted hp,discounted (image_has f hp),discounted (part_has f hp),d,b,e]
  linarith only [mul_le_mul_of_nonneg_left c (add_nonneg
    (show 0 ≤ (n:ℝ)+1 by positivity) ht.1),mul_le_mul_of_nonneg_left (fibre_lane j hp) (sub_nonneg.mpr ht.2)]

variable (hd : InAmbient (ambient S) D)
include hd

theorem width (a : ℝ)
    (upper : ∀ Q : Set (Index (n+1) Unit → Space S), D.has Q → profit X t Q ≤ a)
    (hp : D.has P) : profit X t P ≤ (Fintype.card J : ℝ) * a := by
  classical
  suffices ∀ s : Finset J, ∀ Q : Set (Index (n+1) J → Space S), D.has Q →
      (∀ v ∈ Q, ∀ j ∉ s, select (lane j) v = 0) → profit X t Q ≤ (s.card:ℝ)*a by
    exact this Finset.univ P hp (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Q hq zero
    have eq : Q = {0} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr ((ambient S).zero (hd hq)))
      intro v hv
      exact funext fun p => congrFun (zero v hv p.2 (by simp)) (p.1,())
    rw [eq,zero_test,Finset.card_empty,Nat.cast_zero,zero_mul]
  | @insert j s hj ih =>
    intro Q hq zero
    have f := select_has D (lane (n := n+1) j)
    have cut : D.has (part (select (lane j)) Q) :=
      D.cap hq (ScalarMatrixRules.map_preimage f (bot_has D))
    have b := ih _ cut (by
      intro v hv k hk
      by_cases e : k = j
      · subst k; exact hv.2
      exact zero v hv.1 k (by simp [e,hk]))
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (lane_profit hx ht (hd hq) j).trans (add_le_add (upper _ (ScalarMatrixRules.map_image f hq)) b)

variable (cl : ScalarGenerated.Closed (ambient S) D) (keep : Preserves D X)
include cl keep

theorem per_input (hp : D.has P) :
    profit X t P ≤ Fintype.card J * curve D X ((n:ℝ)+1+t) :=
  width hx ht hd _ (fun _ h => test_le hd cl hx keep ht h) hp

theorem threshold :
    Fractional D X n t ↔ curve D X ((n:ℝ)+1+t) = 0 := by
  refine ⟨fun h => le_antisymm ((upper_iff hd cl hx keep ht).mpr (fun _ hp => h hp))
    (curve_nonneg hd cl keep _),?_⟩
  intro e J _ P hp
  exact (per_input hx ht hd cl keep hp).trans_eq (by rw [e,mul_zero])

#print axioms discounted
#print axioms fibre_lane
#print axioms lane_profit
#print axioms width
#print axioms per_input
#print axioms threshold

end Graviterra.ScalarIteration.History
end

end ScalarRealWidth

section ScalarColumnFractional

/-!
# Graviterra — the exact fractional prediction threshold

A simultaneous prediction inequality for every old input and quotient
is equivalent to a single interpolated test at that length. The proof
uses the reachable subspace to remove the generic part of the column.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {n : ℕ} {J : Type} [Fintype J] {t : ℝ} {P : Set (Index (n+1) J → Space S)}
  (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (ht : t ∈ Icc (0:ℝ) 1)
include hd hx ht

theorem mix (h : Density D X n) (h' : Density D X (n+1)) : Fractional D X n t := by
  intro J _ P hp
  have g : gain X (select prev '' P) ≤ 0 :=
    sub_nonpos.mpr (h (ScalarMatrixRules.map_image (select_has D prev) hp))
  have g' : gain X P ≤ 0 := sub_nonpos.mpr (h' hp)
  exact (profit_upper hx (hd hp) ht).trans ((blend_le ht g g').trans_eq (by simp [blend]))

include keep in
theorem fractional_suffices (h : Fractional D X n t) : Affordable D X ((n:ℝ)+1+t) := by
  intro J _ R Z hr hz det
  exact (predict_paths hd hr hz det hx keep ht n).trans (h (old hr _))

omit hd hx ht in
theorem includes_rect {I K : Type} [Fintype I] {Q : Set (I → Space S)}
    {Z : Set (K → Space S)} (i o : K → I) (hq : (ambient S).alg.has Q) :
    rect Z Z ⊆ saturation i o Q Z := by
  intro v hv
  exact ⟨_,⟨0,(ambient S).zero hq,rfl⟩,v,hv,by rw [AddMonoidHom.map_zero,zero_add]⟩

variable [Module ℚ (Space S)] (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hu : Admissible D U)
include cl l keep hu

theorem fractional_detects (hp : D.has P) :
    ∃ (T : Set ((Fin (n+1) × J) ⊕ (Fin (n+1) × J) → Space S)) (Z : Set (Fin (n+1) × J → Space S)),
      D.has T ∧ D.has Z ∧ VerticalIn T Z ∧ rect Z Z ⊆ T ∧
        profit X t P ≤ valueAt X ((n:ℝ)+1+t) T Z := by
  obtain ⟨Z,hz,hT,det,f⟩ := quotient_formula prev next hd l cl hu hp
  obtain ⟨_,e⟩ := f X hx keep
  refine ⟨_,_,hT,hz,det,includes_rect _ _ (hd hp),?_⟩
  have eq : list U (restrictInput P prev Z) = list U P := by
    ext v
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hu.avoids hp hz prev next
      (of_vertical prev next (hd hz) det) v h.1 ?_⟩,h.2⟩⟩
    exact funext ((res_zero _ _ _ _).mp h.2)
  have a : ∀ k, Density D U k := (all_iff hd cl l hu.graph hu.keep).mpr hu.avoids
  have d := mix hd hu.graph ht (a n) (a (n+1)) (restrict_has prev hp hz)
  rw [profit,eq] at d
  rw [valueAt,← e,saturated_start prev next (hd hz),rank_saturated prev (hd hp) (hd hz),
    ← fraction_charge (hd hp) (hd hz) t,profit]
  unfold list at *
  linarith only [d]

theorem fractional_iff : Fractional D X n t ↔ Affordable D X ((n:ℝ)+1+t) := by
  refine ⟨fractional_suffices hd hx keep ht,?_⟩
  intro h J _ P hp
  obtain ⟨_,_,hT,hz,det,_,e⟩ := fractional_detects hd hx keep ht cl l hu hp
  exact e.trans (h hT hz det)

#print axioms mix
#print axioms includes_rect
#print axioms fractional_suffices
#print axioms fractional_detects
#print axioms fractional_iff

end Graviterra.ScalarIteration
end

end ScalarColumnFractional

section ScalarColumnRate

/-!
# Graviterra — the best real constant for prediction on old quotients

Charge only the rank of the input modulo the old zero class. The
least valid constant is itself valid. It belongs to the unit interval.
A rate definition by inequalities handles zero domains literally.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}
  {a b : ℝ}

structure QuotientTest (D : Old (Space S)) (R : Set (J ⊕ J → Space S))
    (Z : Set (J → Space S)) : Prop where
  relation : D.has R
  zero : D.has Z
  vertical : VerticalIn R Z
  saturated : rect Z Z ⊆ R

def Controls (D : Old (Space S)) (X : Space S →+ Space S) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)},
    QuotientTest D R Z → rank (agreement R X) - rank Z ≤ a * (rank (start R) - rank Z)

def rate (D : Old (Space S)) (X : Space S →+ Space S) :=
  sInf {a : ℝ | Controls D X a}

theorem QuotientTest.inside (h : QuotientTest D R Z) (k : Preserves D X) :
    Z ⊆ agreement R X :=
  fun _ hv => mem_agreement.mpr (h.saturated ⟨hv,k h.zero _ hv⟩)

omit [Fintype J] in
theorem agree_in : agreement R X ⊆ start R :=
  image_mono fun _ h => h.1

theorem QuotientTest.domain (hd : InAmbient (ambient S) D) (h : QuotientTest D R Z) :
    Z ⊆ start R :=
  fun v hv => ⟨Sum.elim v 0,h.saturated ⟨hv,(ambient S).zero (hd h.zero)⟩,rfl⟩

variable (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
include hd

theorem QuotientTest.cost_nonneg (h : QuotientTest D R Z) : 0 ≤ rank (start R) - rank Z :=
  sub_nonneg.mpr (mono (ranks S) (hd h.zero) (hd (start_old h.relation)) (h.domain hd))

theorem Controls.weaken (h : Controls D X a) (le : a ≤ b) : Controls D X b :=
  ⟨h.1.trans le,fun p => (h.2 p).trans (mul_le_mul_of_nonneg_right le
    (QuotientTest.cost_nonneg hd p))⟩

include hx
theorem control_one : Controls D X 1 := by
  refine ⟨zero_le_one,?_⟩
  intro J _ R Z h
  rw [one_mul]
  exact sub_le_sub (mono (ranks S) (agreement_has (hd h.relation) hx)
    (hd (start_old h.relation)) agree_in) le_rfl

theorem rate_nonneg : 0 ≤ rate D X :=
  le_csInf ⟨_,control_one hd hx⟩ (fun _ h => h.1)

omit hd hx in
theorem rate_le (h : Controls D X a) : rate D X ≤ a :=
  csInf_le (show BddBelow {b | Controls D X b} from ⟨0,fun _ g => g.1⟩) h

theorem rate_bound : rate D X ≤ 1 := rate_le (control_one hd hx)

theorem optimal : Controls D X (rate D X) := by
  refine ⟨rate_nonneg hd hx,?_⟩
  intro J _ R Z h
  rcases (h.cost_nonneg hd).eq_or_lt with he|lt
  · have a := (control_one hd hx).2 h
    rw [← he,mul_zero] at a ⊢
    exact a
  apply (div_le_iff₀ lt).mp
  exact le_csInf ⟨_,control_one hd hx⟩ fun _ hb => (div_le_iff₀ lt).mpr (hb.2 h)

theorem controls_iff : Controls D X a ↔ rate D X ≤ a :=
  ⟨rate_le,Controls.weaken hd (optimal hd hx)⟩

theorem rate_iff {q : ℝ} (hq : 0 < q) :
    q * rate D X ≤ 1 ↔
      ∀ {K : Type} [Fintype K] {T : Set (K ⊕ K → Space S)} {Y : Set (K → Space S)},
        QuotientTest D T Y → valueAt X q T Y ≤ 0 := by
  constructor
  · intro e K _ T Y h
    rw [valueAt]
    apply sub_nonpos.mpr
    apply (mul_le_mul_of_nonneg_left ((optimal hd hx).2 h) hq.le).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (h.cost_nonneg hd) e
  intro h
  rw [mul_comm,← le_div_iff₀ hq,← controls_iff hd hx]
  refine ⟨by positivity,?_⟩
  intro K _ T Y g
  have a := sub_nonpos.mp (h g)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hq,mul_comm]
  exact a

#print axioms QuotientTest.domain
#print axioms control_one
#print axioms rate_nonneg
#print axioms rate_bound
#print axioms optimal
#print axioms controls_iff
#print axioms rate_iff

end Graviterra.ScalarIteration
end

end ScalarColumnRate

section ScalarColumnCalibration

/-!
# Graviterra — exact calibration of every integer and fractional test

A single number between zero and one decides the outcome at every
length. Zero means that no old quotient predicts a nonzero input.
The test at the boundary still passes.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X U : Space S →+ Space S} {n : ℕ} {t : ℝ}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

include hd cl l hu hx keep

theorem calibrate (ht : t ∈ Icc (0:ℝ) 1) :
    Fractional D X n t ↔ ((n:ℝ)+1+t) * rate D X ≤ 1 := by
  rw [rate_iff hd hx (add_pos_of_pos_of_nonneg (by positivity : 0 < (n:ℝ)+1) ht.1)]
  constructor
  · intro h J _ R Z p
    exact fractional_suffices hd hx keep ht h p.relation p.zero p.vertical
  intro h J _ P hp
  obtain ⟨_,_,hT,hz,det,s,e⟩ := fractional_detects hd hx keep ht cl l hu hp
  exact e.trans (h ⟨hT,hz,det,s⟩)

theorem integer_rate : Density D X n ↔ ((n:ℝ)+1) * rate D X ≤ 1 := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have q := (fractional_iff hd hx keep ht cl l hu (n := n)).symm.trans
    (calibrate hd cl l hu hx keep ht)
  rw [add_zero] at q
  exact (predictions_iff hd cl l hx keep hu).trans q

theorem rate_zero : rate D X = 0 ↔ Avoids D X := by
  rw [← all_iff hd cl l hx keep]
  constructor
  · intro e n
    rw [integer_rate hd cl l hu hx keep,e,mul_zero]
    exact zero_le_one
  intro h
  by_contra ne
  have g := (rate_nonneg hd hx).lt_of_ne (Ne.symm ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / rate D X)
  have le := (integer_rate hd cl l hu hx keep).mp (h n)
  exact le.not_gt ((div_lt_iff₀ g).mp (hn.trans (lt_add_one _)))

theorem cutoff_rate {d : ℕ} (h : ∀ n, Density D X n ↔ n < d) :
    (d:ℝ) * rate D X ≤ 1 ∧ 1 < ((d:ℝ)+1) * rate D X := by
  have hd0 := (h 0).mp (one hd hx)
  refine ⟨?_,lt_of_not_ge fun le => (lt_irrefl d)
    ((h d).mp ((integer_rate hd cl l hu hx keep).mpr le))⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  rw [Nat.cast_succ]
  exact (integer_rate hd cl l hu hx keep).mp ((h n).mpr (Nat.lt_succ_self n))

#print axioms calibrate
#print axioms integer_rate
#print axioms rate_zero
#print axioms cutoff_rate

end Graviterra.ScalarIteration
end

end ScalarColumnCalibration

section ScalarColumnError

/-!
# Graviterra — prediction bounds apply to every projected experiment

Two useful choices are the least linear bound and the family of
finite-length affine bounds given by the degree law. Projection
does not double either error.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)}
  (i o : J → I) (k : K → I)

structure Bound (D : Old (Space S)) (X : Space S →+ Space S) (q a b : ℝ) : Prop where
  weight : 0 ≤ q
  slope : 0 ≤ a
  pred : ∀ {J : Type} [Fintype J] {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)},
    QuotientTest D R Z → q * (rank (agreement R X) - rank Z) ≤
      a * (rank (start R) - rank Z) + Fintype.card J * b

theorem Controls.linear {a : ℝ} (h : Controls D X a) : Bound D X 1 a 0 := by
  refine ⟨zero_le_one,h.1,?_⟩
  intro J _ R Z p
  rw [one_mul,mul_zero,add_zero]
  exact h.2 p

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hu : Admissible D U) (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  {q a b : ℝ}

include hd cl l hx keep

theorem affine (n : ℕ) : Bound D X ((n:ℝ)+1) 1 (potential D X n) := by
  refine ⟨by positivity,zero_le_one,?_⟩
  intro J _ R Z p
  rw [one_mul,add_comm (rank (start R) - rank Z)]
  exact sub_le_iff_le_add.mp (excess_bound hd cl l hx keep p.relation p.zero p.vertical n)

include hu
theorem Bound.kernel (h : Bound D X q a b) (hp : D.has P) :
    0 ≤ rank (part (residual i o X) P) - rank (part (residual i o U) P) ∧
    q * (rank (part (residual i o X) P) - rank (part (residual i o U) P)) ≤
      a * rank (select i '' P) + Fintype.card J * b := by
  obtain ⟨Z,hz,hr,det,f⟩ := quotient_formula i o hd l cl hu hp
  obtain ⟨sub,eq⟩ := f X hx keep
  rw [eq]
  refine ⟨sub_nonneg.mpr (mono (ranks S) (hd hz) (agreement_has (hd hr) hx) sub),?_⟩
  exact (h.pred ⟨hr,hz,det,includes_rect i o (hd hp)⟩).trans
    (add_le_add (mul_le_mul_of_nonneg_left (domain_budget i o (hd hp) (hd hz)) h.slope) le_rfl)

theorem Bound.score_bound (h : Bound D X q a b) (hp : D.has P) :
    q * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      a * rank (select i '' P) + Fintype.card J * b := by
  have hq : D.has (part (select k) P) :=
    D.cap hp (ScalarMatrixRules.map_preimage (select_has D k) (bot_has D))
  obtain ⟨u,v⟩ := Bound.kernel i o hd cl l hu hx keep h hp
  obtain ⟨w,z⟩ := Bound.kernel i o hd cl l hu hx keep h hq
  rw [projected i o k (hd hp) hx,projected i o k (hd hp) hu.graph] at u v
  have inc : rank (select i '' part (select k) P) ≤ rank (select i '' P) :=
    mono (ranks S) (image_has (select_has (ambient S).alg _) (hd hq))
      (image_has (select_has (ambient S).alg _) (hd hp)) (image_mono (fun _ t => t.1))
  have le := mul_le_mul_of_nonneg_left inc h.slope
  rw [← abs_of_nonneg h.weight,← abs_mul]
  exact abs_le.mpr ⟨by linarith only [mul_nonneg h.weight u,z,le],
    by linarith only [v,mul_nonneg h.weight w]⟩

def Accuracy (D : Old (Space S)) (X U : Space S →+ Space S) (a : ℝ) :=
  0 ≤ a ∧ ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → Space S)},
    D.has P → ∀ (i o : J → I) (k : K → I),
      |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤ a * rank (select i '' P)

theorem accuracy : Accuracy D X U (rate D X) := by
  refine ⟨rate_nonneg hd hx,?_⟩
  intro I J K _ _ _ P hp i o k
  simpa only [one_mul,mul_zero,add_zero] using Bound.score_bound i o k hd cl l hu hx keep
    (optimal hd hx).linear hp

theorem distribution_error (n : ℕ) (hp : D.has P) :
    ((n:ℝ)+1) * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) + Fintype.card J * (distribution hd cl l hx keep).transform n := by
  rw [representation]
  simpa only [one_mul] using Bound.score_bound i o k hd cl l hu hx keep
    (affine hd cl l hx keep n) hp

#print axioms affine
#print axioms Bound.kernel
#print axioms Bound.score_bound
#print axioms accuracy
#print axioms distribution_error

end Graviterra.ScalarIteration
end

end ScalarColumnError

section ScalarRealCalibration

/-!
# Graviterra — first positive defect and projected error at a real length

At any q ≥ 1 the optimal experiment vanishes exactly when q times
the quotient prediction rate is at most one. Away from this region
the same experiment gives an affine bound for arbitrary readouts.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S} {q : ℝ}

theorem split_length (h : 1 ≤ q) :
    ∃ (n : ℕ) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ q = (n:ℝ)+1+t := by
  let n := ⌊q-1⌋₊
  have a : (n:ℝ) ≤ q-1 := Nat.floor_le (sub_nonneg.mpr h)
  have b : q-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨n,q-((n:ℝ)+1),⟨by linarith only [a],by linarith only [b]⟩,by ring⟩

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl hx keep

theorem affine_bound (h : 1 ≤ q) : Bound D X q 1 (curve D X q) := by
  obtain ⟨n,t,ht,rfl⟩ := split_length h
  refine ⟨zero_le_one.trans h,le_rfl.trans zero_le_one,?_⟩
  intro J _ R Z p
  have a := predict_paths hd p.relation p.zero p.vertical hx keep ht n
  have b := a.trans (per_input hx ht hd cl keep (ScalarIteration.old p.relation _))
  rw [one_mul,add_comm (rank (start R) - rank Z)]
  exact sub_le_iff_le_add.mp b

variable [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
include l hu

theorem cutoff (q : ℝ) : curve D X q = 0 ↔ q * rate D X ≤ 1 := by
  rcases le_total q 1 with h|h
  · exact iff_of_true (vanish hd cl keep _ h)
      ((mul_le_of_le_one_left (rate_nonneg hd hx) h).trans (rate_bound hd hx))
  obtain ⟨n,t,ht,rfl⟩ := split_length h
  exact (threshold hx ht hd cl keep).symm.trans (calibrate hd cl l hu hx keep ht)

theorem observation_bound (h : 1 ≤ q) {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {P : Set (I → Space S)} (hp : D.has P) (i o : J → I) (k : K → I) :
    q * |score (ranked S) P i o k X - score (ranked S) P i o k U| ≤
      rank (select i '' P) + Fintype.card J * curve D X q := by
  simpa only [one_mul] using Bound.score_bound i o k hd cl l hu hx keep
    (affine_bound hd cl hx keep h) hp

#print axioms split_length
#print axioms affine_bound
#print axioms cutoff
#print axioms observation_bound

end Graviterra.ScalarIteration.History
end

end ScalarRealCalibration

section RealDegreeClassification

/-!
# Graviterra — converse and inversion of a real degree profile

Every supported subprobability gives an admissible profile. An atom is
a jump of the observable right derivative. The vanishing test at x
detects the absence of mass strictly below x, even at an atom.
-/

noncomputable section
namespace Graviterra.RealDegree

open Set Function MeasureTheory Filter

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem hinge_convex (x y a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b = 1) :
    hinge (a*x+b*y) d ≤ a*hinge x d + b*hinge y d := by
  apply max_le
  · have w : a*x+b*y-d = a*(x-d)+b*(y-d) := by
      linarith only [congrArg (fun t : ℝ => t*d) e]
    rw [w]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

theorem Represents.profile (h : Represents μ f) : Profile f := by
  let _ := h.finite
  have e : f = transform μ := funext h.formula
  rw [e]
  have i := integrable h.support
  constructor
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul,transform]
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add ((i x).const_mul a) ((i y).const_mul b)]
    exact integral_mono (i _) (((i x).const_mul a).add ((i y).const_mul b))
      fun d => hinge_convex x y a b d ha hb hab
  · intro x y hxy
    exact integral_mono (i x) (i y) fun d => sub_nonneg.mp (difference hxy d).1
  · intro x y hxy
    unfold transform
    rw [← integral_sub (i y) (i x)]
    refine (integral_mono ((i y).sub (i x)) (integrable_const (y-x))
      (fun d => (difference hxy d).2)).trans ?_
    rw [integral_const,smul_eq_mul]
    have m : μ.real univ ≤ 1 := by
      simpa only [ENNReal.toReal_one] using! ENNReal.toReal_mono ENNReal.one_ne_top h.total
    exact mul_le_of_le_one_left (sub_nonneg.mpr hxy) m
  exact fun _ hx => zero h.support hx

theorem classification : Profile f ↔ ∃! μ : Measure ℝ, Represents μ f :=
  ⟨Profile.representation,fun ⟨_,h,_⟩ => h.profile⟩

theorem Represents.interval (h : Represents μ f) {a b : ℝ} (le : a ≤ b) :
    μ.real (Ioc a b) = right f b - right f a := by
  have p := h.profile
  rw [h.unique p.represents,measureReal_def,p.cdf.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p.cdf.mono le)),p.cdf_eq,p.cdf_eq]

theorem Represents.atom (h : Represents μ f) (x : ℝ) :
    μ.real {x} = right f x - leftLim (right f) x := by
  have p := h.profile
  have e : (p.cdf : ℝ → ℝ) = right f := funext p.cdf_eq
  rw [h.unique p.represents,measureReal_def,p.cdf.measure_singleton,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p.cdf.mono.leftLim_le le_rfl)),e]

theorem Represents.zero_iff (h : Represents μ f) (x : ℝ) :
    f x = 0 ↔ μ (Iio x) = 0 := by
  let _ := h.finite
  have eq : f x = ∫ d, hinge x d ∂μ := h.formula x
  have pos : 0 ≤ᵐ[μ] hinge x := Eventually.of_forall fun _ => le_max_right _ _
  rw [eq,integral_eq_zero_iff_of_nonneg_ae pos (integrable h.support x)]
  change (∀ᵐ d ∂μ, hinge x d = 0) ↔ μ (Iio x) = 0
  have a (d : ℝ) : hinge x d = 0 ↔ x ≤ d :=
    ⟨fun z => sub_nonpos.mp ((le_max_left (x-d) 0).trans_eq z),
      fun hd => max_eq_right (sub_nonpos.mpr hd)⟩
  simp_rw [a]
  rw [ae_iff]
  simp only [not_le]
  rfl

#print axioms Represents.profile
#print axioms classification
#print axioms Represents.interval
#print axioms Represents.atom
#print axioms Represents.zero_iff

end Graviterra.RealDegree
end

end RealDegreeClassification

section RealDegreeRounding

/-!
# Graviterra — triangular rounding to the integer degree law

Each real degree splits between the adjacent integers with weights
preserving its mean. Infinite degree retains its entire mass. The finite
identity comes from a second difference, the infinite one from the
limit of first differences. No finite first moment is required.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set Filter MeasureTheory ScalarIteration
open scoped Topology

variable {μ : Measure ℝ} {f : ℝ → ℝ}

theorem triangle (x d : ℝ) :
    (hinge (x+1) d - hinge x d) - (hinge x d - hinge (x-1) d) =
      max (1 - |d-x|) 0 := by
  unfold hinge
  rcases le_total d x with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr a),max_eq_left (by linarith : 0 ≤ x+1-d),
      max_eq_left (sub_nonneg.mpr a)]
    rw [max_def,max_def]
    split_ifs <;> linarith
  rw [abs_of_nonneg (sub_nonneg.mpr a),max_eq_right (sub_nonpos.mpr a),
    max_eq_right (by linarith : x-1-d ≤ 0)]
  simp only [sub_zero]
  congr 1
  linarith

theorem Represents.triangle (h : Represents μ f) (x : ℝ) :
    (f (x+1) - f x) - (f x - f (x-1)) = ∫ d, max (1 - |d-x|) 0 ∂μ := by
  let _ := h.finite
  have e : f = transform μ := funext h.formula
  rw [e]
  unfold transform
  have a := integrable h.support
  have b : Integrable (fun d => hinge (x+1) d - hinge x d) μ := (a (x+1)).sub (a x)
  have c : Integrable (fun d => hinge x d - hinge (x-1) d) μ := (a x).sub (a (x-1))
  rw [← integral_sub (a (x+1)) (a x),← integral_sub (a x) (a (x-1)),← integral_sub b c]
  exact integral_congr_ae (Eventually.of_forall (RealDegree.triangle x))

theorem Represents.slope_limit (h : Represents μ f) :
    Tendsto (fun x => f (x+1) - f x) atTop (𝓝 (μ.real univ)) := by
  let _ := h.finite
  have t : Tendsto (fun x => ∫ d, hinge (x+1) d - hinge x d ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun x =>
        ((hinge_continuous (x+1)).sub (hinge_continuous x)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => Eventually.of_forall fun d => ?_
      obtain ⟨a,b⟩ := difference (lt_add_one x).le d
      rw [Real.norm_eq_abs,abs_of_nonneg a]
      exact b.trans_eq (add_sub_cancel_left _ _)
    refine Eventually.of_forall fun d => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop d] with x hx
    rw [hinge,hinge,max_eq_left (by linarith : 0 ≤ x+1-d),max_eq_left (sub_nonneg.mpr hx)]
    linarith
  rw [integral_const,smul_eq_mul,mul_one] at t
  refine t.congr' (Eventually.of_forall fun x => ?_)
  change (∫ d, hinge (x+1) d - hinge x d ∂μ) = f (x+1) - f x
  rw [integral_sub (integrable h.support (x+1)) (integrable h.support x)]
  exact congrArg₂ (· - ·) (h.formula (x+1)).symm (h.formula x).symm

variable (h : Represents μ f) (p : DegreeLaw) (e : ∀ n : ℕ, f ((n:ℝ)+1) = p.transform n)
include h e

theorem Represents.rounding (k : ℕ) :
    p.mass k = ∫ d, max (1 - |d - ((k:ℝ)+1)|) 0 ∂μ := by
  rw [← h.triangle]
  have z (x : ℝ) (le : x ≤ 1) : f x = 0 := (h.formula x).trans (zero h.support le)
  cases k with
  | zero =>
    rw [DegreeLaw.mass_zero,← e,Nat.cast_zero,Nat.cast_one,zero_add,
      z 1 le_rfl,sub_self,z 0 zero_le_one]
    simp only [sub_zero]
  | succ k =>
    rw [DegreeLaw.mass_succ,← e (k+1+1),← e (k+1),← e k]
    simp only [Nat.cast_succ,add_sub_cancel_right]

theorem Represents.infinity : p.infinity = 1 - μ.real univ := by
  have a : Tendsto p.cdf atTop (𝓝 (1 - p.infinity)) :=
    p.total.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have b : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_succ] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have t : Tendsto p.cdf atTop (𝓝 (μ.real univ)) := by
    refine (h.slope_limit.comp b).congr' (Eventually.of_forall fun n => ?_)
    change f ((n:ℝ)+1+1) - f ((n:ℝ)+1) = p.cdf n
    rw [← DegreeLaw.step,← e,← e,Nat.cast_succ]
  linarith only [tendsto_nhds_unique a t]

omit e in
theorem Represents.samples_iff :
    (∀ n : ℕ, f ((n:ℝ)+1) = p.transform n) ↔
    ∀ k : ℕ, p.mass k = ∫ d, max (1 - |d - ((k:ℝ)+1)|) 0 ∂μ := by
  refine ⟨h.rounding p,?_⟩
  intro m
  have z (x : ℝ) (le : x ≤ 1) : f x = 0 := (h.formula x).trans (zero h.support le)
  suffices ∀ n : ℕ, f ((n:ℝ)+1) = p.transform n ∧ f ((n:ℝ)+1+1) = p.transform (n+1)
    from fun n => (this n).1
  intro n
  induction n with
  | zero =>
    have b := m 0
    rw [DegreeLaw.mass_zero,← h.triangle,Nat.cast_zero,zero_add,
      z 1 le_rfl,sub_self,z 0 zero_le_one] at b
    simp only [sub_zero] at b
    rw [Nat.cast_zero,zero_add,DegreeLaw.initial]
    exact ⟨z 1 le_rfl,b.symm⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    refine ⟨ih.2,?_⟩
    have b := m (n+1)
    rw [DegreeLaw.mass_succ,← h.triangle,Nat.cast_succ,add_sub_cancel_right,ih.2,ih.1] at b
    exact (sub_left_inj.mp (sub_left_inj.mp b)).symm

#print axioms triangle
#print axioms Represents.triangle
#print axioms Represents.slope_limit
#print axioms Represents.rounding
#print axioms Represents.infinity
#print axioms Represents.samples_iff

end Graviterra.RealDegree
end

end RealDegreeRounding

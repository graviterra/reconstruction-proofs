module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

section PrimaryMinimum

/-!
# Graviterra — invariant minimizers in complete rank lattices

A continuous submodular objective need not live on a compact lattice.
Summable errors give a minimizer by tail joins. Strict rank then gives
a largest minimizer, fixed by every symmetry of the optimization problem.
This is the selection step in the restricted independent-list estimate.
-/

noncomputable section
namespace Graviterra.General.Primary.Minimum
open Filter Topology

variable {L : Type*} [CompleteLattice L]

/-- Only sequential continuity on the two kinds of chains is needed. -/
structure ContinuousOrder (F : L → ℝ) : Prop where
  up : ∀ u : ℕ → L, Monotone u →
    Tendsto (fun n => F (u n)) atTop (𝓝 (F (⨆ n, u n)))
  down : ∀ u : ℕ → L, Antitone u →
    Tendsto (fun n => F (u n)) atTop (𝓝 (F (⨅ n, u n)))

private def merge (u : ℕ → L) (i : ℕ) : ℕ → L
  | 0 => u i
  | j+1 => merge u i j ⊔ u (i+j+1)

private def tail (u : ℕ → L) (i : ℕ) := ⨆ j, merge u i j

private theorem merge_mono (u : ℕ → L) (i : ℕ) : Monotone (merge u i) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem le_tail (u : ℕ → L) {i k : ℕ} (h : i ≤ k) : u k ≤ tail u i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  refine le_iSup_of_le l ?_
  cases l with
  | zero => exact le_rfl
  | succ l => exact le_sup_right

private theorem tail_anti (u : ℕ → L) : Antitone (tail u) := by
  intro i k h
  apply iSup_le
  intro j
  induction j with
  | zero => exact le_tail u h
  | succ j ih => exact sup_le ih (le_tail u (by omega))

private def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem eps_strict (n : ℕ) : eps (n+1) < eps n := by
  unfold eps
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  rw [Nat.cast_succ]
  linarith

private theorem eps_zero : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem attained (F : L → ℝ) (hb : BddBelow (Set.range F))
    (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y) :
    ∃ z, ∀ x, F z ≤ F x := by
  let m := sInf (Set.range F)
  have hl (x : L) : m ≤ F x := csInf_le hb ⟨x, rfl⟩
  have approx (i : ℕ) : ∃ x, F x < m + (eps i - eps (i+1)) := by
    have h : m < m + (eps i - eps (i+1)) := by linarith [eps_strict i]
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty F) h
    exact ⟨x, hx⟩
  choose u hu using approx
  have bound (i j : ℕ) :
      F (merge u i j) ≤ m + eps i - eps (i+j+1) := by
    induction j with
    | zero =>
      change F (u i) ≤ m + eps i - eps (i+1)
      linarith [hu i]
    | succ j ih =>
      rw [merge]
      have h := hs (merge u i j) (u (i+j+1))
      have t := hl (merge u i j ⊓ u (i+j+1))
      rw [show i+(j+1)+1 = i+j+1+1 by omega]
      linarith [hu (i+j+1)]
  have ub (i : ℕ) : F (tail u i) ≤ m + eps i := by
    apply le_of_tendsto (hc.up _ (merge_mono u i))
    exact Eventually.of_forall fun j => (bound i j).trans
      (sub_le_self _ (eps_pos _).le)
  have lim := eps_zero.const_add m
  rw [add_zero] at lim
  have h := le_of_tendsto_of_tendsto (hc.down _ (tail_anti u)) lim
    (Eventually.of_forall ub)
  exact ⟨_, fun x => h.trans (hl x)⟩

theorem greatest (F r : L → ℝ) (hr : StrictMono r)
    (hb : BddBelow (Set.range F)) (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y) :
    ∃ z, (∀ x, F z ≤ F x) ∧ ∀ x, F x ≤ F z → x ≤ z := by
  obtain ⟨z, hz⟩ := attained F hb hc hs
  let S := {x | F x = F z}
  have sup_closed (x y : L) (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S := by
    change F x = F z at hx
    change F y = F z at hy
    change F (x ⊔ y) = F z
    linarith [hs x y, hz (x ⊓ y), hz (x ⊔ y)]
  let M := sSup (r '' S)
  have hbdd : BddAbove (r '' S) := by
    exact ⟨r ⊤, by rintro _ ⟨x, _, rfl⟩; exact hr.monotone le_top⟩
  have approx (i : ℕ) : ∃ x ∈ S, M - eps i < r x := by
    have hn : (r '' S).Nonempty := ⟨r z, z, rfl, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hn (sub_lt_self M (eps_pos i))
    exact ⟨x,hx,ht⟩
  choose u hu ha using approx
  let m := tail u 0
  have hin : F m = F z := by
    have hj (j : ℕ) : merge u 0 j ∈ S := by
      induction j with
      | zero => exact hu 0
      | succ j ih => exact sup_closed _ _ ih (hu _)
    exact tendsto_nhds_unique (hc.up _ (merge_mono u 0))
      (tendsto_const_nhds.congr fun j => Eq.symm (show F (merge u 0 j) = F z from hj j))
  have hrm : M ≤ r m := by
    have t := (tendsto_const_nhds (x := M)).sub eps_zero
    rw [sub_zero] at t
    exact le_of_tendsto t (Eventually.of_forall fun j =>
      (ha j).le.trans (hr.monotone (le_tail u (Nat.zero_le j))))
  refine ⟨m, fun x => hin.trans_le (hz x), ?_⟩
  intro x hx
  have hxs : x ∈ S := le_antisymm (hx.trans_eq hin) (hz x)
  have hxm : r (x ⊔ m) ≤ M := le_csSup hbdd ⟨_, sup_closed x m hxs hin, rfl⟩
  by_contra hne
  have hlt : m < x ⊔ m := lt_of_le_not_ge le_sup_right (fun h => hne (le_sup_left.trans h))
  exact (hr hlt).not_ge (hxm.trans hrm)

/-- Transfer a nonnegativity test from fixed labels to all labels. -/
theorem invariant_test {ι : Type*} (G : ι → L ≃o L) (F r : L → ℝ)
    (hr : StrictMono r) (hb : BddBelow (Set.range F)) (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y)
    (pres : ∀ i x, F (G i x) = F x)
    (check : ∀ x, (∀ i, G i x = x) → 0 ≤ F x) :
    ∀ x, 0 ≤ F x := by
  obtain ⟨z, hz, hmax⟩ := greatest F r hr hb hc hs
  have hfix (i : ι) : G i z = z := by
    have e := pres i ((G i).symm z)
    rw [OrderIso.apply_symm_apply] at e
    refine le_antisymm (hmax _ (pres i _).le) ?_
    simpa using (G i).monotone (hmax _ e.ge)
  exact fun x => (check z hfix).trans (hz x)

end Graviterra.General.Primary.Minimum

#print axioms Graviterra.General.Primary.Minimum.attained
#print axioms Graviterra.General.Primary.Minimum.greatest
#print axioms Graviterra.General.Primary.Minimum.invariant_test

end
end PrimaryMinimum

section RealDegreeProfile

/-!
# Graviterra — the right derivative of a real column profile

The right derivative is an increasing right-continuous function, bounded
between zero and one. It vanishes strictly below one, leaving room for an
atom at one. Its Stieltjes measure is therefore a subprobability.
-/

noncomputable section
namespace Graviterra.General.RealDegree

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
end Graviterra.General.RealDegree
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
namespace Graviterra.General.RealDegree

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

end Graviterra.General.RealDegree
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
namespace Graviterra.General.RealDegree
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

end Graviterra.General.RealDegree
end

end RealDegree

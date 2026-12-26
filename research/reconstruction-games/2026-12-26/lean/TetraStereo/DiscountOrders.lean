module
public import TetraStereo.DiscountGerm
public import Mathlib.Order.Filter.FilterProduct
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology Polynomial
open scoped Classical IntermediateField
/-! Graviterra · Rational absorbing games with arbitrary stage rewards. -/
namespace Graviterra.Discount
open Graviterra.Absorption
variable {I J : Type} [Fintype I] [Fintype J]


theorem leading {x : H} (hx : Near x 0) (h : x ≠ 0) (a : ℚ⟮x⟯) (ha : a ≠ 0) :
    ∃ k : ℤ, ∃ u : H, ∃ q : ℚ, q ≠ 0 ∧ Near u q ∧ (a:H) = x^k * u := by
  obtain ⟨p,r,e⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ _).mp a.property
  have hp : p ≠ 0 := fun eq => ha (Subtype.ext (e.trans (by simp [eq])))
  have hr : r ≠ 0 := fun eq => ha (Subtype.ext (e.trans (by simp [eq])))
  obtain ⟨m,u,b,hb,hu,ep⟩ := factor hx p hp
  obtain ⟨n,v,c,hc,hv,er⟩ := factor hx r hr
  refine ⟨(m:ℤ)-n,u/v,b/c,div_ne_zero hb hc,?_,?_⟩
  · rw [Rat.cast_div];exact hu.div hv (by exact_mod_cast hc)
  · rw [e,ep,er,zpow_sub₀ h,zpow_natCast,zpow_natCast,div_mul_div_comm]

theorem near_sum {ι : Type} (s : Finset ι) (f : ι → H) (b : ι → ℝ)
    (h : ∀ i ∈ s, Near (f i) (b i)) : Near (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using near_zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem shifted {x v u : H} {α : ℝ} {q : ℚ} (hx : Near x 0) (hv : Near v α) (hu : Near u q)
    (a b : ℤ) (h : a ≤ b) (i : ℕ) :
    Near (x^(b-a) * u * v^i) (((if b = a then q else 0 : ℚ):ℝ)*α^i) := by
  rcases h.eq_or_lt with e|e
  · subst b
    simpa using hu.mul (hv.pow i)
  · have ht : (b-a).toNat ≠ 0 := by omega
    have eh : x^(b-a) = x^(b-a).toNat := by
      rw [← zpow_natCast,Int.toNat_of_nonneg (by omega)]
    rw [eh]
    simpa [e.ne',zero_pow ht] using ((hx.pow (b-a).toNat).mul hu).mul (hv.pow i)

theorem low_degree (α : ℝ) (s : Finset ℕ) (c : ℕ → ℚ)
    (he : ∑ i ∈ s, (c i:ℝ) * α^i = 0) (k : ℕ) (hk : k ∈ s) (hc : c k ≠ 0)
    (m : ℕ) (hm : ∀ i ∈ s, i ≤ m) :
    IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ m := by
  let p := ∑ i ∈ s, C (c i)*X^i
  have hp : p ≠ 0 := by
    intro h
    have e := congrArg (fun t : ℚ[X] => t.coeff k) h
    simp [p,hk] at e
    exact hc e
  have er : aeval α p = 0 := by simpa [p] using he
  refine ⟨⟨_,hp,er⟩,(natDegree_le_of_dvd (minpoly.dvd ℚ α er) hp).trans ?_⟩
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (hm i hi)


/-- A bounded-degree relation over rational functions of an infinitesimal
specializes to a nontrivial relation at the limit, without a regularity assumption. -/
theorem specialize {x v : H} {α : ℝ} (hx : Near x 0) (h : x ≠ 0) (hv : Near v α)
    (ha : IsAlgebraic ℚ⟮x⟯ v) :
    IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ (minpoly ℚ⟮x⟯ v).natDegree := by
  let p := minpoly ℚ⟮x⟯ v
  have hp : p ≠ 0 := minpoly.ne_zero ha.isIntegral
  have hr : aeval v p = 0 := minpoly.aeval _ v
  rw [aeval_def,eval₂_eq_sum,Polynomial.sum_def] at hr
  choose! k u q hq hu he using fun i (hi : i ∈ p.support) =>
    leading hx h _ (mem_support_iff.mp hi)
  obtain ⟨l,hl,hmin⟩ := p.support.exists_min_image k (support_nonempty.mpr hp)
  let c i := if k i = k l then q i else 0
  let f i := x^(k i-k l)*u i*v^i
  have hz : ∑ i ∈ p.support, f i = 0 := by
    apply (mul_eq_zero.mp (show x^(k l) * (∑ i ∈ p.support,f i) = 0 from ?_)).resolve_left
      (zpow_ne_zero _ h)
    rw [mul_sum,← hr]
    refine sum_congr rfl fun i hi => ?_
    change x^(k l) * (x^(k i-k l)*u i*v^i) = (p.coeff i:H) * v^i
    rw [he i hi,← mul_assoc,← mul_assoc,← zpow_add₀ h,add_sub_cancel]
  have hlim := near_sum p.support f (fun i => (c i:ℝ)*α^i)
    (fun i hi => shifted hx hv (hu i hi) _ _ (hmin i hi) _)
  rw [hz] at hlim
  exact low_degree α _ c (hlim.unique near_zero) l hl (by simpa [c] using hq l hl)
    _ (fun i hi => le_natDegree_of_ne_zero (mem_support_iff.mp hi))

end Graviterra.Discount


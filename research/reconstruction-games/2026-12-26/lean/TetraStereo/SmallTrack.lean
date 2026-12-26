module
public import TetraStereo.SmallDiagonal

@[expose] public section
/-!
# Graviterra · A quantitative calculus for the rounding step

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A tracked pair consists of an original real entry and an approximant.
At budget R both are bounded by R and their difference by ε times R.
Multiplications consume an extra factor of two for the two errors.
-/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix
variable {ε R S x y z w : ℝ}

structure Track (ε R x y : ℝ) : Prop where
  a : |x| ≤ R
  b : |y| ≤ R
  d : |x-y| ≤ ε*R

namespace Track
theorem mono (h : Track ε R x y) (he : 0 ≤ ε) (hrs : R ≤ S) : Track ε S x y :=
  ⟨h.a.trans hrs,h.b.trans hrs,h.d.trans (mul_le_mul_of_nonneg_left hrs he)⟩

theorem fixed (he : 0 ≤ ε) (hx : |x| ≤ R) : Track ε R x x :=
  ⟨hx,hx, by simpa using mul_nonneg he ((abs_nonneg _).trans hx)⟩

theorem zero (he : 0 ≤ ε) (hr : 0 ≤ R) : Track ε R 0 0 := fixed he (by simpa)

theorem neg (h : Track ε R x y) : Track ε R (-x) (-y) :=
  ⟨by simpa using h.a,by simpa using h.b,by rw [neg_sub_neg,abs_sub_comm];exact h.d⟩

theorem add (h : Track ε R x y) (k : Track ε S z w) : Track ε (R+S) (x+z) (y+w) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.a k.a),
    (abs_add_le _ _).trans (add_le_add h.b k.b),?_⟩
  rw [show x+z-(y+w) = (x-y)+(z-w) by ring,mul_add]
  exact (abs_add_le _ _).trans (add_le_add h.d k.d)

theorem sub (h : Track ε R x y) (k : Track ε S z w) : Track ε (R+S) (x-z) (y-w) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Track ε R x y) (k : Track ε S z w) (he : 0 ≤ ε) :
    Track ε (2*R*S) (x*z) (y*w) := by
  have hr := (abs_nonneg _).trans h.a
  have hs := (abs_nonneg _).trans k.a
  have d : R*S ≤ 2*R*S := by nlinarith
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.a k.a (abs_nonneg _) hr).trans d
  · rw [abs_mul]
    exact (mul_le_mul h.b k.b (abs_nonneg _) hr).trans d
  · rw [show x*z-y*w = (x-y)*z+y*(z-w) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,show ε*(2*R*S) = ε*R*S+R*(ε*S) by ring]
    exact add_le_add (mul_le_mul h.d k.a (abs_nonneg _) (mul_nonneg he hr))
      (mul_le_mul h.b k.d (abs_nonneg _) hr)

theorem sum {I : Type} [Fintype I] {x y : I → ℝ}
    (h : ∀ i, Track ε R (x i) (y i)) :
    Track ε (Fintype.card I * R) (∑ i, x i) (∑ i, y i) := by
  refine ⟨?_,?_,?_⟩
  · apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s := univ) fun i _ => (h i).a)
  · apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s := univ) fun i _ => (h i).b)
  · rw [← sum_sub_distrib,mul_left_comm]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s := univ) fun i _ => (h i).d)

theorem prod {I : Type} {x y : I → ℝ} (he : 0 ≤ ε)
    (h : ∀ i, Track ε R (x i) (y i)) (s : Finset I) :
    Track ε ((2*R)^s.card) (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fixed (x := 1) he (le_of_eq (abs_one (α := ℝ)))
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (h i).mul ih he

theorem robust (h : Track ε R x y) (hr : 2 ≤ R) (hx : 1 ≤ R * |x|)
    (hsmall : ε*R^3 ≤ 1) : y ≠ 0 ∧ 1 ≤ (2*R)*|y| := by
  have hp : 0 < R := by linarith
  have h' := abs_sub_abs_le_abs_sub x y
  have he : R^2 * (|x| - |y|) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (h'.trans h.d) (sq_nonneg R)).trans
    rwa [show R^2*(ε*R) = ε*R^3 by ring]
  have hr' : 1 ≤ 2*R*|y| := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith [mul_le_mul_of_nonneg_left hx hp.le]
  exact ⟨fun hy => by norm_num [hy] at hr',hr'⟩

theorem inv (h : Track ε R x y) (hr : 2 ≤ R) (he : 0 ≤ ε)
    (hx : 1 ≤ R * |x|) (hsmall : ε*R^3 ≤ 1) : Track ε (R^4) x⁻¹ y⁻¹ := by
  have h1 : 1 ≤ R := by linarith
  have hn : x ≠ 0 := fun e => by norm_num [e] at hx
  obtain ⟨hm,hy⟩ := h.robust hr hx hsmall
  have hx' : |x⁻¹| ≤ R := by
    rw [abs_inv,inv_le_iff_one_le_mul₀ (abs_pos.mpr hn)]
    exact hx
  have hy' : |y⁻¹| ≤ R^2 := by
    rw [abs_inv,inv_le_iff_one_le_mul₀ (abs_pos.mpr hm)]
    exact hy.trans (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
  refine ⟨hx'.trans (le_self_pow₀ h1 (by decide)),hy'.trans
    (pow_le_pow_right₀ h1 (by decide)),?_⟩
  rw [show x⁻¹ - y⁻¹ = (y-x)*x⁻¹*y⁻¹ by field_simp,
    abs_mul,abs_mul,abs_sub_comm,show ε*R^4 = ε*R*R*R^2 by ring]
  exact mul_le_mul (mul_le_mul h.d hx' (abs_nonneg _) (by positivity)) hy'
    (abs_nonneg _) (by positivity)

end Track
end Graviterra.Absorption.Small

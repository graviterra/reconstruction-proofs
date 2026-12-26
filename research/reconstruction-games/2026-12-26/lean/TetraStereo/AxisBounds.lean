module
public import TetraStereo.AxisGram
/-! Graviterra · Spectral packing for the price of isolation. -/
@[expose] public noncomputable section
open Matrix Finset
open scoped Classical
namespace Graviterra.Isolation.Axis
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}
variable {A D : Mat k d} {U : Mat k k}


theorem singular_bound (hd : 0 < d) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i j, |A i j| ≤ M) (i : Fin k) :
    singular A i ≤ (d:ℝ)*((k:ℝ)*M) := by
  obtain ⟨U,hu,_,hs⟩ := svd A
  have ht (j : Fin d) : |(Uᵀ*A) i j| ≤ (k:ℝ)*M := by
    rw [Matrix.mul_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    have e (l : Fin k) : |Uᵀ i l * A l j| ≤ M := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (contract hu l i)).trans (h _ _)
    simpa using sum_le_sum (s:=univ) (fun l _ => e l)
  rw [singular,←hs,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have ub := sum_le_sum (s:=univ) (fun j _ => sq_le_sq.mpr ((ht j).trans (le_abs_self _)))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ub
  rw [mul_pow]
  exact ub.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by exact_mod_cast (show 1 ≤ d from hd)) (by decide)) (sq_nonneg _))

theorem except (f : Fin k → ℝ) {T : ℝ} (hf : ∀ i, 0 ≤ f i)
    (ht : ∀ i, f i ≤ T) (i : Fin k) :
    ∏ j, f j ≤ f i * T^(k-1) := by
  rw [←mul_prod_erase univ f (mem_univ i)]
  refine mul_le_mul_of_nonneg_left ?_ (hf _)
  simpa [card_erase_of_mem] using prod_le_prod₀ (s:=univ.erase i)
    (fun j _ => hf j) (fun j _ => ht j)

theorem Spaced.normalize (h : Spaced A R) (hr : 0 < R) :
    ((R:ℝ)+1)^d ≤ (2*(k:ℝ)*d+1)^k * ∏ i, (1+singular A i) := by
  apply (h.spectrum hr).trans
  have e : (2*(k:ℝ)*d+1)^k = ∏ _ : Fin k, (2*(k:ℝ)*d+1) := by simp
  rw [e,←prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    unfold singular
    positivity
  intro i _
  have hn : 0 ≤ singular A i := Real.sqrt_nonneg _
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) d)]

theorem refinement (hd : 0 < d) {M : ℝ} (hm : 1 ≤ M)
    (ha : ∀ i j, |A i j| ≤ M) (i : Fin k) :
    ∏ j, (1+singular A j) ≤ (1+singular A i) * (((d:ℝ)*k+1)*M)^(k-1) := by
  apply except _ (fun j => add_nonneg zero_le_one (Real.sqrt_nonneg _))
  intro j
  change 1 + singular A j ≤ _
  linarith [singular_bound hd (zero_le_one.trans hm) ha j]

end Graviterra.Isolation.Axis

module
public import TetraStereo.SmallParameter

@[expose] public section
/-! Graviterra · Coefficient bounds and uniform visibility. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


open Polynomial

theorem prod_coeff_bound (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (s : Finset (Fin n)) (r : ℕ) :
    ‖(∏ i ∈ s, (X - C (z i))).coeff r‖ ≤ 2^s.card := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    simp only [prod_empty,card_empty,pow_zero,coeff_one]
    split <;> simp
  | @insert a s h ih =>
    rw [prod_insert h,card_insert_of_notMem h,mul_comm, mul_sub,
      coeff_sub,coeff_mul_C,pow_succ]
    apply le_trans (norm_sub_le _ _)
    rw [norm_mul,mul_two]
    apply add_le_add _ (mul_le_of_le_one_right (norm_nonneg _) (hz a) |>.trans (ih r))
    cases r with
    | zero => simp
    | succ l => rw [coeff_mul_X];exact ih l

theorem assign_bound {S : Scale (n+1+1)} {r c : ℝ} {t : Vec n ℂ}
    (hr : |r| ≤ S.w k) (hc : |c| ≤ S.w k) (ht : ∀ i, ‖t i‖ ≤ 1/8) :
    ∀ i j, |assigned r c t i j| ≤ S.w (k+3) := by
  intro i j
  have hcoef : ‖(nodePoly t).coeff j.val‖ ≤ S.w (k+1) := by
    apply le_trans (prod_coeff_bound t (fun i => (ht i).trans (by norm_num)) univ j.val)
    simp only [card_univ,Fintype.card_fin]
    exact (pow_le_pow_left₀ (by norm_num) (S.lo k) (n+1)).trans (S.power _ (by omega))
  have hite (a) : |if j = a then r else 0| ≤ S.w k := by split;exact hr;simp [(S.pos _).le]
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp only [assigned,Matrix.of_apply,Fin.lastCases_last,closing]
    apply le_trans (abs_sub _ _)
    apply S.add ((hite _).trans (S.mono (by omega)))
    rw [abs_mul]
    exact S.mul (hc.trans (S.mono (by omega))) ((Complex.abs_re_le_norm _).trans hcoef)
      (abs_nonneg _)
  · simp only [assigned,Matrix.of_apply,Fin.lastCases_castSucc]
    apply le_trans (abs_add_le _ _)
    have h' : |if j = a.succ then c else 0| ≤ S.w k := by split;exact hc;simp [(S.pos _).le]
    exact (S.add (hite _) h').trans (S.mono (by omega))

theorem geo_visible {t : ℂ} (ht : ‖t‖ ≤ 1/8) :
    1/2 ≤ ‖∑ j : Fin (n+1), t ^ j.val‖ := by
  have h := geom_sum_mul t (n+1)
  rw [← Fin.sum_univ_eq_sum_range] at h
  have he := congrArg norm h
  rw [norm_mul] at he
  have h1 : ‖t - 1‖ ≤ 9/8 := (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  have h2 : 7/8 ≤ ‖t ^ (n+1) - 1‖ := by
    have hu := norm_sub_norm_le (1:ℂ) (t^(n+1))
    rw [norm_one,norm_pow,norm_sub_rev] at hu
    have hp := pow_le_of_le_one (norm_nonneg _) (by linarith : ‖t‖ ≤ 1)
      (show n+1 ≠ 0 by omega)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (∑ j : Fin (n+1),t^j.val))]

end Graviterra.Absorption.Small

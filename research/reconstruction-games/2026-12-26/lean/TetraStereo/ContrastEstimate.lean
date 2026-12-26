module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Graviterra · A determinant bound with one distinguished contrast column. -/
@[expose] public noncomputable section
open Finset Matrix
namespace Graviterra.Construction

theorem contrast_estimate {n : ℕ}
    (M : Matrix (Option (Fin (n+1))) (Option (Fin (n+1))) ℝ)
    (H B : ℝ) (hh : 0 ≤ H) (hb : 0 ≤ B)
    (h : ∀ i (j : Fin (n+1)), |M i (some j)| ≤ H) (h0 : ∀ i, |M i none| ≤ B) :
    |M.det| ≤ ((n+2).factorial:ℝ) * B * H^(n+1) := by
  rw [det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  have card : Fintype.card (Equiv.Perm (Option (Fin (n+1)))) = (n+2).factorial := by
    rw [Fintype.card_perm,Fintype.card_option,Fintype.card_fin]
  rw [mul_assoc,← card,← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun σ _ => ?_
  rw [abs_mul,← Int.cast_abs,Equiv.Perm.sign_abs,Int.cast_one,one_mul,
    Finset.abs_prod,Fintype.prod_option]
  refine mul_le_mul (h0 _) ?_ (prod_nonneg fun _ _ => abs_nonneg _) hb
  have bound := prod_le_prod₀ (s:=univ)
    (f:=fun j : Fin (n+1) => |M (σ (some j)) (some j)|)
    (g:=fun _ => |H|) (fun _ _ => abs_nonneg _)
    (fun j _ => (h _ j).trans (le_abs_self _))
  simpa [abs_of_nonneg hh] using bound

end Graviterra.Construction

module
public import TetraStereo.AsymptoticResonance
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open Matrix
variable {J F : Type} [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
variable (A : Matrix I J F) (P : Matrix J I F)

/-- The residual is zero exactly when P is an inner inverse. -/
def residual := A - A * P * A

/-- A pivot on the residual. This kills column j and preserves
every column already cleared, without assuming a rank. -/
def advance (i : I) (j : J) : Matrix J I F :=
  P + (residual A P i j)⁻¹ • vecMulVec ((1 - P * A).col j) ((1 - A * P).row i)

theorem residual_advance (i : I) (j : J) (k : I) (l : J) :
    residual A (advance A P i j) k l = residual A P k l -
      (residual A P i j)⁻¹ * (residual A P k j * residual A P i l) := by
  unfold residual advance
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    mul_vecMulVec,vecMulVec_mul,← col_mul_eq_mulVec_col,← row_mul_eq_vecMul_row,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,← Matrix.mul_assoc,
    sub_add_eq_sub_sub]
  rfl

variable [DecidableEq F]

/-- Finite sweep through the given columns. -/
def sweep (rows : List I) : List J → Matrix J I F
  | [] => 0
  | j::l =>
    let B := sweep rows l
    match rows.find? (fun i => decide (residual A B i j ≠ 0)) with
    | none => B
    | some i => advance A B i j

theorem sweep_exact (rows : List I) (hr : ∀ i, i ∈ rows) (cols : List J) :
    ∀ j ∈ cols, ∀ i, residual A (sweep A rows cols) i j = 0 := by
  induction cols with
  | nil => simp
  | cons j l ih =>
    intro k hk t
    rw [sweep]
    dsimp only
    split
    next h =>
      rcases List.mem_cons.mp hk with rfl|hk
      · have hh := List.find?_eq_none.mp h t (hr t)
        simpa using hh
      exact ih _ hk t
    next i h =>
      rw [residual_advance]
      rcases List.mem_cons.mp hk with rfl|hk
      · have neq : residual A (sweep A rows l) i k ≠ 0 := by simpa using List.find?_some h
        rw [mul_comm _ (residual A _ i k),← mul_assoc,inv_mul_cancel₀ neq,one_mul,sub_self]
      rw [ih _ hk i,ih _ hk t,mul_zero,mul_zero,sub_zero]

theorem inner (rows : List I) (hr : ∀ i, i ∈ rows)
    (cols : List J) (hc : ∀ j, j ∈ cols) : A * (sweep A rows cols * A) = A := by
  rw [← Matrix.mul_assoc]
  ext i j
  exact (sub_eq_zero.mp (sweep_exact A rows hr cols j (hc j) i)).symm


end Graviterra.Transfer.IntegralKernel

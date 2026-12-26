module
public import TetraStereo.AxisBox
/-! Graviterra · Spectral packing for the price of isolation. -/
@[expose] public noncomputable section
open Matrix Finset
open scoped Classical
namespace Graviterra.Isolation.Axis
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}
variable {A D : Mat k d} {U : Mat k k}


theorem entries (U : Mat k k) (D : Mat k d) (u : Cube d R) (i : Fin k) :
    entry (U*D) u i = ∑ l, U i l * entry D u l := by
  simp only [entry,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem contract (hU : U * Uᵀ = 1) (i j : Fin k) : |U i j| ≤ 1 := by
  have h : ∑ a, (U i a)^2 = 1 := by
    simpa [Matrix.mul_apply,sq] using congrArg (fun V => V i i) hU
  have t := single_le_sum (f:=fun a => (U i a)^2) (fun a _ => sq_nonneg _) (mem_univ j)
  nlinarith [abs_nonneg (U i j),sq_abs (U i j)]

theorem Spaced.rotated (h : Spaced A R) (hr : 0 < R) (e : A = U * D)
    (hU : U*Uᵀ = 1) : ((R:ℝ)+1)^d ≤ ∏ i, (2*((k:ℝ)*width D i)+1) := by
  have hp : (0:ℝ) < R := by positivity
  let X (z : Cube d R) i := (k:ℝ)*entry D z i / R
  have hw (i) : 0 ≤ width D i := sum_nonneg fun _ _ => abs_nonneg _
  refine boxes (L:=fun i => (k:ℝ)*width D i) (X:=X) (fun i => mul_nonneg
    (Nat.cast_nonneg _) (hw _)) ?_ ?_
  · intro z i
    unfold X
    rw [abs_div,abs_of_pos hp,abs_mul,Nat.abs_cast,div_le_iff₀ hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (estimate D z i) (Nat.cast_nonneg _)
  intro u v ne
  obtain ⟨i,hi⟩ := h u v ne
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  by_contra! no
  rw [e,entries,entries,←sum_sub_distrib] at hi
  have b (j : Fin k) : |U i j*entry D u j-U i j*entry D v j| < (R:ℝ)/k := by
    have hl := no j
    unfold X at hl
    rw [←sub_div,←mul_sub,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hk,div_lt_iff₀ hp,one_mul] at hl
    rw [←mul_sub,abs_mul]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (contract hU i j))
    rwa [lt_div_iff₀ hk,mul_comm]
  have hu : (univ : Finset (Fin k)).Nonempty := ⟨i,mem_univ i⟩
  have hy := (hi.trans (abs_sum_le_sum_abs _ _)).trans_lt (sum_lt_sum_of_nonempty hu fun j _ => b j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hk.ne'] at hy
  exact (lt_irrefl _) hy

end Graviterra.Isolation.Axis

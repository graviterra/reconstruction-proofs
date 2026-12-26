module
public import TetraStereo.PencilSpec

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField
namespace Graviterra.Absorption.Pencil

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

/-- A full-rank perturbation of the rank-one frame, preserving prescribed
row moments and column sums at the same time. -/
def frame (t w : I → ℝ) (s : ℝ) : Matrix I I ℝ :=
  s • (1 - vecMulVec t w) +
    vecMulVec 1 (fun i => (1 + s*(∑ j, t j)/(Fintype.card I : ℝ)) * w i -
      s/(Fintype.card I : ℝ))

omit [Nonempty I] in
theorem frame_zero (t w : I → ℝ) : frame t w 0 = vecMulVec 1 w := by
  simp [frame]

omit [Nonempty I] in
theorem continuous_frame (t w : I → ℝ) : Continuous (frame t w) := by
  unfold frame
  refine (continuous_id.smul continuous_const).add
    (continuous_const.matrix_vecMulVec (continuous_pi fun i => ?_))
  fun_prop

theorem frame_properties (t w : I → ℝ) (h : w ⬝ᵥ t = 1) (hw : (∑ i, w i) ≠ 0)
    (s : ℝ) (hs : s ≠ 0) :
    IsUnit (frame t w s).det ∧ frame t w s *ᵥ t = 1 ∧
    (1 : I → ℝ) ᵥ* frame t w s = (Fintype.card I : ℝ) • w := by
  let n : ℝ := Fintype.card I
  have hn : n ≠ 0 := by unfold n; positivity
  let r : I → ℝ := fun i => (1 + s*(∑ j, t j)/n) * w i - s/n
  let S := frame t w s
  have act (z : I → ℝ) (i : I) :
      (S *ᵥ z) i = s * (z i - (w ⬝ᵥ z) * t i) + r ⬝ᵥ z := by
    simp [S,frame,add_mulVec,sub_mulVec,smul_mulVec,vecMulVec_mulVec, mul_comm,r,n]
    rfl
  have col : (1 : I → ℝ) ᵥ* S = n • w := by
    ext i
    simp only [S,frame,vecMul_add,vecMul_smul,vecMul_sub,vecMul_one,vecMul_vecMulVec,
      one_dotProduct,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    change s*(1 - _)+ n * ((1 + s*(∑ j, t j)/n) * w i - s/n) = _
    field_simp
    ring
  refine ⟨?_, ?_, col⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    suffices ∀ z, S *ᵥ z = 0 → z = 0 by
      intro a b hab
      exact sub_eq_zero.mp (this (a-b) (by rw [mulVec_sub,hab,sub_self]))
    intro z hz
    have hz' := congrArg (fun a => (1 : I → ℝ) ⬝ᵥ a) hz
    simp only [dotProduct_mulVec,col,smul_dotProduct,smul_eq_mul,dotProduct_zero] at hz'
    have hwz := (mul_eq_zero.mp hz').resolve_left hn
    have hc (i : I) : z i = -(r ⬝ᵥ z)/s := by
      have hi := act z i
      rw [hz,hwz,zero_mul,sub_zero,Pi.zero_apply] at hi
      rw [eq_div_iff hs,mul_comm]
      exact eq_neg_of_add_eq_zero_left hi.symm
    have ht : (∑ i, w i) * (-(r ⬝ᵥ z)/s) = 0 := by
      rw [sum_mul]
      convert hwz using 1
      exact sum_congr rfl fun i _ => by rw [← hc]
    ext i
    exact (hc i).trans ((mul_eq_zero.mp ht).resolve_left hw)
  · have hr : r ⬝ᵥ t = 1 := by
      simp only [r,dotProduct,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
      change (1 + _ / n) * (w ⬝ᵥ t) - _ = _
      rw [h]
      ring
    ext i
    rw [act,h,hr]
    simp

end Graviterra.Absorption.Pencil

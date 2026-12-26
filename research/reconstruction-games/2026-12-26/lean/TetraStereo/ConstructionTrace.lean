module
public import TetraStereo.ConstructionOpen
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Graviterra • the arithmetic trace gap and its boundary identity. -/
open Matrix Polynomial
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem full_charpoly (T : Mat n ℚ) (α : ℝ)
    (hd : (minpoly ℚ α).natDegree = n+1) {v : Vec n ℝ} (hv : v ≠ 0)
    (hx : cast T *ᵥ v = α • v) : T.charpoly = minpoly ℚ α := by
  have he : Polynomial.aeval α T.charpoly = 0 := by
    rw [Polynomial.aeval_def,← Polynomial.eval_map,← Matrix.charpoly_map,
      Matrix.eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v,hv,?_⟩
    change (Matrix.scalar _ α - cast T) *ᵥ v = 0
    rw [Matrix.sub_mulVec,hx]
    simp
  have hi : IsIntegral ℚ α := IsAlgebraic.isIntegral ⟨T.charpoly,T.charpoly_monic.ne_zero,he⟩
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) T.charpoly_monic
    (minpoly.dvd ℚ α he) (by simp [Matrix.charpoly_natDegree_eq_dim,hd])

def gap (n : ℕ) (α : ℝ) : ℝ := -((minpoly ℚ α).nextCoeff:ℝ) - (n+1:ℝ)*α

theorem gap_ne (α : ℝ) (ha : Irrational α) : gap n α ≠ 0 := by
  intro h
  unfold gap at h
  apply ha
  refine ⟨-(minpoly ℚ α).nextCoeff/((n:ℚ)+1),?_⟩
  push_cast
  rw [div_eq_iff (by positivity)]
  linarith

theorem gap_eq (Q B : Mat n ℚ) (hq : IsUnit Q) (α : ℝ)
    (hd : (minpoly ℚ α).natDegree = n+1) {v : Vec n ℝ} (hv : v ≠ 0)
    (hx : cast B *ᵥ v = α • (cast Q *ᵥ v)) :
    (cast Q⁻¹ * (cast B - α • cast Q)).trace = gap n α := by
  have hI : cast Q⁻¹ * cast Q = 1 := by
    rw [← mul_cast,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Q).mp hq)]
    ext i j; by_cases h : i=j <;> simp [cast,h,Matrix.one_apply]
  have hT : cast (Q⁻¹*B) *ᵥ v = α • v := by
    rw [mul_cast,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,hI, Matrix.one_mulVec]
  have hc := full_charpoly _ α hd hv hT
  rw [Matrix.mul_sub,Matrix.mul_smul,hI,← mul_cast,Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_one]
  have htr : (cast (Q⁻¹ * B)).trace = ((Q⁻¹ * B).trace:ℝ) := by
    simp [cast,Matrix.trace]
  rw [htr, Matrix.trace_eq_neg_charpoly_nextCoeff,hc]
  simp [gap,mul_comm]

lemma mask_transpose : (mask n ℝ)ᵀ = mask n ℝ := by
  ext i j; by_cases h : i=j <;> simp [mask,h,Ne.symm]

theorem mask_trace (W : Mat n ℝ) (hw : Legal (mask n ℝ) W) :
    ((mask n ℝ)⁻¹ * W).trace =
      W 0 0 + ∑ i : Fin n, (W i.succ 0 - W 0 0 + W 0 i.succ) := by
  let T := (mask n ℝ)⁻¹ * W
  have hQ : mask n ℝ * T = W := Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp unit_mask)
  have h (j : Fin (n+1)) : Tᵀ j = unrow (Wᵀ j) := by
    have he : (Tᵀ j ᵥ* mask n ℝ) = Wᵀ j := by
      have h' := congrArg Matrix.transpose hQ
      rw [Matrix.transpose_mul,mask_transpose] at h'
      exact congrArg (fun M => M j) h'
    rw [← he,unrow_mask]
  have h₀ : T 0 0 = W 0 0 - ∑ i : Fin n, (W 0 0 - W i.succ 0) := by
    simpa [unrow] using congrFun (h 0) 0
  have h₁ (i : Fin n) : T i.succ i.succ = W 0 i.succ := by
    have hzero := hw i.succ i.succ (by simp [mask])
    simpa [unrow,hzero] using congrFun (h i.succ) i.succ
  change T.trace = _
  simp [Matrix.trace,Fin.sum_univ_succ,h₀,h₁,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring


module
public import TetraStereo.ConstructionTrace
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.FieldTheory.Separable

/-! Graviterra • a simple-root lower bound uniform in the rational coarse reward table. -/
open Matrix Polynomial Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

/-- Full algebraic degree fixes the entire determinant along the mask pencil. -/
theorem pencil_abs_det (α : ℝ) (hd : (minpoly ℚ α).natDegree = n+1)
    (E : Mat n ℚ) (y : Vec n ℝ) (hy : y ≠ 0)
    (he : cast E *ᵥ y = α • (mask n ℝ *ᵥ y)) (z : ℝ) :
    |(cast E - z • mask n ℝ).det| =
      |(mask n ℝ).det| * |((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval z| := by
  let Q := mask n ℚ
  let T := Q⁻¹ * E
  have hQ : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).mp unit_mask
  have hI : cast Q⁻¹ * mask n ℝ = 1 := by
    rw [← cast_mask,← mul_cast,Matrix.nonsing_inv_mul _ hQ]
    ext i j; by_cases h : i=j <;> simp [cast,h,Matrix.one_apply]
  have hT : cast T *ᵥ y = α • y := by
    rw [show T = Q⁻¹ * E from rfl,mul_cast,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,hI,Matrix.one_mulVec]
  have hchar : (cast T).charpoly = (minpoly ℚ α).map (algebraMap ℚ ℝ) := by
    rw [← full_charpoly _ α hd hy hT,← Matrix.charpoly_map]
    rfl
  have hM : mask n ℝ * cast T = cast E := by
    rw [← cast_mask,← mul_cast]
    exact congrArg cast (Matrix.mul_nonsing_inv_cancel_left Q E hQ)
  have hN : mask n ℝ * (Matrix.scalar _ z - cast T) = -(cast E - z • mask n ℝ) := by
    rw [Matrix.mul_sub,hM,neg_sub,← Matrix.scalar_comm z (fun x => Commute.all _ x),
      Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]
  rw [← hchar,Matrix.eval_charpoly,← abs_mul,← Matrix.det_mul,hN,Matrix.det_neg,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

/-- A simple real root gives a positive one-sided lower slope. -/
theorem root_slope (p : ℝ[X]) (α : ℝ) (hr : p.eval α = 0) (hp : p.Separable) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → c*t ≤ |p.eval (α+t)| := by
  have hn : (derivative p).eval α ≠ 0 := by
    simpa using hp.aeval_derivative_ne_zero (x:=α) (by simpa using hr)
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot (a:=α) (p:=p)).mpr hr
  have he : q.eval α ≠ 0 := by
    simpa [hq,derivative_mul] using hn
  let c := |q.eval α|/2
  have hc : 0 < c := half_pos (abs_pos.mpr he)
  have hδ : ∀ᶠ z in 𝓝 α, c < |q.eval z| :=
    continuousAt_const.eventually_lt q.continuousAt.abs (by unfold c;linarith [abs_pos.mpr he])
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp hδ
  refine ⟨c,ε,hc,hε,fun t ht ht' => ?_⟩
  have hu' : c < |q.eval (α+t)| := hu (by
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos ht];exact ht')
  rw [hq,eval_mul,eval_sub,eval_X,eval_C,add_sub_cancel_left,abs_mul,abs_of_pos ht,mul_comm c]
  exact mul_le_mul_of_nonneg_left hu'.le ht.le

theorem contrast_poly (α : ℝ) (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ (E : Mat n ℚ) (y : Vec n ℝ),
      y ≠ 0 → cast E *ᵥ y = α • (mask n ℝ *ᵥ y) →
      ∀ t : ℝ, 0 < t → t < ε → c*t ≤ |(cast E - (α+t) • mask n ℝ).det| := by
  have hi : IsIntegral ℚ α := by
    by_contra h
    rw [minpoly.eq_zero h,natDegree_zero] at hd
    omega
  have hr : ((minpoly ℚ α).map (algebraMap ℚ ℝ)).eval α = 0 := by
    rw [eval_map,← aeval_def,minpoly.aeval]
  obtain ⟨c,ε,hc,hε,hu⟩ := root_slope _ α hr (minpoly.irreducible hi).separable.map
  have hm : 0 < |(mask n ℝ).det| :=
    abs_pos.mpr ((Matrix.isUnit_iff_isUnit_det _).mp unit_mask).ne_zero
  refine ⟨|(mask n ℝ).det| * c,ε,mul_pos hm hc,hε,fun E y hy he t ht ht' => ?_⟩
  rw [pencil_abs_det α hd E y hy he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu t ht ht') hm.le

end
end Graviterra.Construction


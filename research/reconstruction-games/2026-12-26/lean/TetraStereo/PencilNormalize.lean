module
public import TetraStereo.PencilField

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField
namespace Graviterra.Absorption.Pencil

variable {I : Type} [Fintype I] [DecidableEq I]
variable {α μ : ℝ} {T : Matrix I I ℚ} {v w : I → ℝ}

/-- The normalization parameter is carried by a rational vector constraint.
Neither eigenvector need be positive at this stage. -/
theorem prescribe (ha : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (hm : μ ∈ ℚ⟮α⟯) (hp : 0 < μ) (hv : liftQ T *ᵥ v = α • v)
    (hw : w ᵥ* liftQ T = α • w) (h : w ⬝ᵥ v = 1) :
    ∃ (y z : I → ℝ) (t : I → ℚ), (∑ i, y i) = 1 ∧ (∑ i, z i) ≠ 0 ∧
      z ⬝ᵥ (fun i => (t i : ℝ)) = 1 ∧ z ⬝ᵥ y = μ ∧
      liftQ T *ᵥ y = α • y ∧ z ᵥ* liftQ T = α • z := by
  have hwt : liftQ Tᵀ *ᵥ w = α • w := by rw [lift_transpose,mulVec_transpose,hw]
  have sv := sum_ne ha hd hv (by intro e;simp [e] at h)
  have sw := sum_ne ha hd hwt (by intro e;simp [e] at h)
  let y := (∑ i, v i)⁻¹ • v
  let x := (∑ i, w i)⁻¹ • w
  have sy : ∑ i, y i = 1 := by simp [y,← mul_sum,sv]
  have sx : ∑ i, x i = 1 := by simp [x,← mul_sum,sw]
  have hy : liftQ T *ᵥ y = α • y := by unfold y;rw [mulVec_smul,hv,smul_comm]
  have hx : liftQ Tᵀ *ᵥ x = α • x := by unfold x;rw [mulVec_smul,hwt,smul_comm]
  have bn := (basis_of_sum ha hd hy sy).1
  have bm := (basis_of_sum ha hd hx sx).1
  have mk (z : I → ℝ) (e : Submodule.span ℚ (Set.range z) = ℚ⟮α⟯.toSubalgebra.toSubmodule)
      (i : I) : z i ∈ ℚ⟮α⟯ := by
    change z i ∈ ℚ⟮α⟯.toSubalgebra.toSubmodule
    rw [← e];exact Submodule.subset_span (Set.mem_range_self i)
  have hxym : x ⬝ᵥ y ∈ ℚ⟮α⟯ :=
    sum_mem fun i _ => mul_mem (mk x bm i) (mk y bn i)
  have hxy : x ⬝ᵥ y ≠ 0 := by
    simp [x,y,smul_dotProduct,dotProduct_smul,h,sw,sv]
  have e : (x ⬝ᵥ y) / μ ∈ Submodule.span ℚ (Set.range x) := by
    rw [bm]
    change (x ⬝ᵥ y) / μ ∈ ℚ⟮α⟯
    exact div_mem hxym hm
  obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp e
  have ht' : x ⬝ᵥ (fun i => (t i : ℝ)) = (x ⬝ᵥ y) / μ := by
    simpa [dotProduct,mul_comm,Algebra.smul_def] using ht
  refine ⟨y,(μ/(x ⬝ᵥ y)) • x,t,sy,?_,?_,?_,hy,?_⟩
  · simp [← mul_sum,sx,hxy,hp.ne']
  · rw [smul_dotProduct,ht',smul_eq_mul];field_simp
  · rw [smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hxy]
  · rw [lift_transpose,mulVec_transpose] at hx
    rw [smul_vecMul,hx,smul_comm]

end Graviterra.Absorption.Pencil

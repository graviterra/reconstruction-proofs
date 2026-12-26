module
public import TetraStereo.PencilNear

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField
namespace Graviterra.Absorption.Pencil

variable {I : Type} [Fintype I] [DecidableEq I]
variable {α μ ε : ℝ} {w v : I → ℝ} {T : Matrix I I ℚ}

private def acceptable (α ε μ : ℝ) (D Q : Matrix I I ℝ) :=
  ∀ i j, 0 < D i j ∧ D i j < Q i j ∧ Q i j < 1 ∧
    |Q i j - μ| < ε ∧ |D i j - μ * α| < ε

private theorem admit_frames (h0 : 0 < α) (h1 : α < 1) (he : 0 < ε)
    (hp : 0 < μ) (hm : μ < 1) (hv : liftQ T *ᵥ v = α • v) (h : w ⬝ᵥ v = μ) :
    ∀ᶠ p : Matrix I I ℝ × Matrix I I ℝ in 𝓝 (vecMulVec 1 w, vecMulVec 1 v),
      acceptable α ε μ (p.1 * liftQ T * p.2ᵀ) (p.1 * p.2ᵀ) := by
  let p : Matrix I I ℝ × Matrix I I ℝ := (vecMulVec 1 w, vecMulVec 1 v)
  let q := fun z : Matrix I I ℝ × Matrix I I ℝ => z.1 * z.2ᵀ
  let d := fun z : Matrix I I ℝ × Matrix I I ℝ => z.1 * liftQ T * z.2ᵀ
  have cq : Continuous q := continuous_fst.matrix_mul continuous_snd.matrix_transpose
  have cd : Continuous d :=
    (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd.matrix_transpose
  unfold acceptable
  simp only [eventually_all]
  intro i j
  have cqij : ContinuousAt (fun z => q z i j) p :=
    ((continuous_apply _).comp ((continuous_apply _).comp cq)).continuousAt
  have cdij : ContinuousAt (fun z => d z i j) p :=
    ((continuous_apply _).comp ((continuous_apply _).comp cd)).continuousAt
  have eq : q p i j = μ := by simpa [q,p,Matrix.mul_apply,dotProduct] using h
  have ed : d p i j = μ * α := by
    have e : (w ᵥ* liftQ T) ⬝ᵥ v = μ * α := by
      rw [← dotProduct_mulVec,hv,dotProduct_smul,h,smul_eq_mul,mul_comm]
    simpa [d,p,Matrix.mul_apply,dotProduct,vecMul] using e
  have ex : d p i j < q p i j := by rw [ed,eq]; exact mul_lt_of_lt_one_right hp h1
  refine (continuousAt_const.eventually_lt cdij (by rw [ed]; exact mul_pos hp h0)).and
    ((cdij.eventually_lt cqij ex).and
      ((cqij.eventually_lt continuousAt_const (by rwa [eq])).and ?_))
  have a : ∀ᶠ z in 𝓝 p, |q z i j - μ| < ε :=
    (cqij.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simpa [eq])
  have b : ∀ᶠ z in 𝓝 p, |d z i j - μ * α| < ε :=
    (cdij.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simpa [ed])
  exact a.and b

variable [Nonempty I]

theorem two_frames (h0 : 0 < α) (h1 : α < 1) (he : 0 < ε) (hp : 0 < μ) (hm : μ < 1)
    (hv : liftQ T *ᵥ v = α • v) (h : w ⬝ᵥ v = μ)
    (sv : ∑ i, v i = 1) (sw : (∑ i, w i) ≠ 0) (t : I → ℚ) (ht : w ⬝ᵥ up t = 1) :
    ∃ (A B : Matrix I I ℚ) (x y : I → ℝ), Change ε w A x ∧ Change ε v B y ∧
      (∀ i j, 0 < (A*T*Bᵀ) i j ∧ (A*T*Bᵀ) i j < (A*Bᵀ) i j ∧ (A*Bᵀ) i j < 1) ∧
      (∀ i j, |((A*Bᵀ) i j:ℝ) - μ| < ε) ∧ (∀ i j, |((A*T*Bᵀ) i j:ℝ) - μ*α| < ε) := by
  obtain ⟨U,hU,V,hV,H⟩ := mem_nhds_prod_iff.mp (admit_frames h0 h1 he hp hm hv h)
  obtain ⟨A,x,hx,hA⟩ := near w t ht sw he hU
  have hv' : v ⬝ᵥ up (1:I → ℚ) = 1 := by rw [up_one,dotProduct_one,sv]
  obtain ⟨B,y,hy,hB⟩ := near v 1 hv' (by rw [sv];exact one_ne_zero) he hV
  have e : acceptable α ε μ (liftQ (A*T*Bᵀ)) (liftQ (A*Bᵀ)) := by
    simp only [map_mul]
    exact H (show (liftQ A,liftQ B) ∈ U ×ˢ V from ⟨hA,hB⟩)
  refine ⟨A,B,x,y,hx,hy,fun i j => ?_,fun i j => (e i j).2.2.2.1,fun i j => (e i j).2.2.2.2⟩
  have hi := e i j
  simp only [liftQ_apply] at hi
  exact_mod_cast And.intro hi.1 (And.intro hi.2.1 hi.2.2.1)

end Graviterra.Absorption.Pencil

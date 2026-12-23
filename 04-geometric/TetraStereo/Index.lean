module
public import TetraStereo.Determinant
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.FieldSimp
@[expose] public section
/-! Graviterra · Simple four-dimensional index obstruction. -/
noncomputable section
open Matrix Set
namespace Graviterra.FirstWin

def height (x : Row 4) := (∑ i, x i) - 1
def anchors (D : Sq 4) (x : Row 4) :=
  -(D * (1 + replicateCol Unit (-x) * replicateRow Unit 1))
variable {L : AddSubgroup (Row 4)} [DiscreteTopology L] {V : Set (Row 4)}
  {c : Row 4 →ₗ[ℝ] ℝ} {h : Row 4 → Row 4 →ₗ[ℝ] ℝ} {D : Sq 4} {x : Row 4}


private theorem det_anchors (D : Sq 4) (x : Row 4) :
    (anchors D x).det = -D.det * height x := by
  rw [anchors,det_neg,det_mul,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,height]
  ring

private theorem col_anchors (D : Sq 4) (x : Row 4) (i : Fin 4) :
    (anchors D x).col i = D *ᵥ x - D.col i := by
  ext j
  rw [anchors, Matrix.mul_add, Matrix.mul_one]
  simp [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  ring

private theorem sum_anchors (D : Sq 4) (x : Row 4) :
    anchors D x *ᵥ x = height x • (D *ᵥ x) := by
  ext j
  have e (i) : anchors D x j i = (D *ᵥ x) j - D j i := by
    exact congrFun (col_anchors D x i) j
  simp only [Matrix.mulVec,dotProduct,e,Pi.smul_apply,smul_eq_mul,height,sub_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

private theorem height_gt (gt : ∀ i, 1 < x i) : 3 < height x := by
  unfold height
  have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => gt i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at this
  norm_num at this
  linarith

/-- D has the four primitive deficit directions as columns. x consists
of the coordinates of the top in those directions. -/
theorem simple_bound (a : Configuration L V (pole 3) c h)
    (lattice : drop 3 '' (L : Set (Row 4)) = (grid 3 : Set (Row 3)))
    (rep : D *ᵥ x = pole 3) (reg : D.det ≠ 0) (gt : ∀ i, 1 < x i)
    (rays : ∀ i, pole 3 - D.col i ∈ V) :
    |D.det| * ∏ i, x i < 2 * (height x)^3 := by
  have m := height_gt gt
  have pos : 0 < height x := by linarith
  have r (i : Fin 4) : (anchors D x).col i ∈ V := by
    rw [col_anchors,rep];exact rays i
  have re : (anchors D x).det ≠ 0 := by
    rw [det_anchors]; exact mul_ne_zero (neg_ne_zero.mpr reg) pos.ne'
  let t := (height x)⁻¹ • x
  have pt (i : Fin 4) : 0 < t i := by
    exact mul_pos (inv_pos.mpr pos) (zero_lt_one.trans (gt i))
  have e : anchors D x *ᵥ t = pole 3 := by
    rw [Matrix.mulVec_smul,sum_anchors,inv_smul_smul₀ pos.ne',rep]
  have z := determinant_bound a lattice (by decide) r re pt e
  have prod : ∏ i, t i = (∏ i, x i) / (height x)^4 := by
    simp [t,Finset.prod_mul_distrib,div_eq_mul_inv,mul_comm]
  rw [prod,det_anchors,abs_mul,abs_neg,abs_of_pos pos] at z
  norm_num at z
  field_simp at z
  linarith

end Graviterra.FirstWin

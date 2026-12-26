module
public import TetraStereo.PencilFrame

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField
namespace Graviterra.Absorption.Pencil

variable {I : Type} [Fintype I] [DecidableEq I]

def up (t : I → ℚ) : I → ℝ := fun i => t i

omit [Fintype I] [DecidableEq I] in
theorem up_one : up (1:I → ℚ) = 1 := by ext; simp [up]

theorem up_mul (A : Matrix I I ℚ) (t : I → ℚ) :
    up (A *ᵥ t) = liftQ A *ᵥ up t := by
  ext i
  simp [mulVec,dotProduct,up]

omit [DecidableEq I] in
private theorem dot_one (w : I → ℝ) (t : I → ℚ) (h : w ⬝ᵥ up t = 1) :
    ∃ p : I → ℚ, p ⬝ᵥ t = 1 := by
  classical
  have ht : t ≠ 0 := by intro e; simp [e,up,dotProduct] at h
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ht
  exact ⟨fun i => if k = i then (t k)⁻¹ else 0, by
    simpa [dotProduct,ite_mul] using inv_mul_cancel₀ hk⟩

/-- Rational approximation preserving exactly one fixed moment in each row. -/
theorem constrained (w : I → ℝ) (t : I → ℚ) (h : w ⬝ᵥ up t = 1)
    {U : Set (Matrix I I ℝ)} (A : Matrix I I ℝ) (hA : A *ᵥ up t = 1)
    (hU : U ∈ 𝓝 A) : ∃ S : Matrix I I ℚ, liftQ S ∈ U ∧ liftQ S *ᵥ up t = 1 := by
  obtain ⟨p,hp⟩ := dot_one w t h
  let F := fun B : Matrix I I ℝ => B + vecMulVec (1 - B *ᵥ up t) (up p)
  have cf : Continuous F := continuous_id.add
    ((continuous_const.sub (continuous_id.matrix_mulVec continuous_const)).matrix_vecMulVec
      continuous_const)
  have hf : F A = A := by simp [F,hA]
  have hd : DenseRange (liftQ (ι := I)) := by
    have d : DenseRange (fun u : I → ℚ => fun i => (u i : ℝ)) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    exact DenseRange.piMap (fun _ => d)
  have hu : ∀ᶠ B in 𝓝 A, F B ∈ U := cf.continuousAt (by rwa [hf])
  obtain ⟨B,hb⟩ := hd.mem_nhds hu
  let S := B + vecMulVec (1 - B *ᵥ t) p
  refine ⟨S,?_,?_⟩
  · have e : liftQ S = F (liftQ B) := by
      ext i j
      simp [S,F,vecMulVec,up,mulVec,dotProduct]
    exact e.symm ▸ hb
  · rw [← up_mul]
    simp [S,add_mulVec,vecMulVec_mulVec,hp,up_one]

theorem isUnit_of_lift {A : Matrix I I ℚ} (h : IsUnit (liftQ A).det) :
    IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro he
  apply h.ne_zero
  change ((algebraMap ℚ ℝ).mapMatrix A).det = 0
  rw [← RingHom.map_det, he,map_zero]

theorem lift_inv (A : Matrix I I ℚ) (hu : IsUnit (liftQ A).det) :
    liftQ A⁻¹ = (liftQ A)⁻¹ := by
  calc
    _ = liftQ A⁻¹ * (liftQ A * (liftQ A)⁻¹) := by rw [mul_nonsing_inv _ hu, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul _ (isUnit_of_lift hu),
      map_one,one_mul]

end Graviterra.Absorption.Pencil

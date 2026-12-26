module
public import TetraStereo.SmallRegular

@[expose] public section
/-! Graviterra · Bounded visible eigenvectors. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


def Seen (B : Scale (n+1)) (k : ℕ) (T : Mat n ℝ) (eigen : ℂ) : Prop :=
  ∃ v : Vec n ℂ, cmplx T *ᵥ v = eigen • v ∧
    1 ≤ B.w k*‖v 0‖ ∧ ∀ i, ‖v i‖ ≤ B.w k

namespace Regular
variable {e : ℝ} (h : Regular B k e)
include h

theorem seen_alpha (α : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    Seen B (k+1) (realTable α e Z) (α:ℂ) := by
  refine ⟨Complex.ofRealHom ∘ rightLaw n e,?_,by simp [rightLaw,B.one],fun i => ?_⟩
  · funext i
    rw [cmplx, ← RingHom.map_mulVec,lifted_right]
    simp
  · simpa using (h.laws.2.1 i).trans (B.mono (show k ≤ k+1 by omega))

theorem seen_other (α : ℝ) {Z : Matrix (Fin n) (Fin n) ℝ} {δ : ℂ} {x : Fin n → ℂ}
    (hv : Z.map Complex.ofRealHom *ᵥ x = δ • x)
    (hx : 1/2 ≤ ‖∑ j, x j‖) (hx' : ∀ j, ‖x j‖ ≤ 1) :
    Seen B (k+1) (realTable α e Z) ((α:ℂ) + δ) := by
  let F := (leftLift n e).map Complex.ofRealHom
  let G := (rightLift n e).map Complex.ofRealHom
  have hgf : G * F = 1 := by
    unfold G F
    rw [← Matrix.map_mul,lift_product h.small,Matrix.map_one] <;> simp
  have ht : cmplx (realTable α e Z) =
      (α:ℂ) • (1 : Mat n ℂ) + F * (Z.map Complex.ofRealHom * G) := by
    unfold F G cmplx realTable
    rw [← Matrix.map_mul,← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, Matrix.one_apply]
    split <;> simp
  refine ⟨F *ᵥ x, ?_, ?_,fun i => ?_⟩
  · rw [ht, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec x G F,hgf,Matrix.one_mulVec,hv, Matrix.mulVec_smul]
  · have hne := sub_pos.mpr h.small.2.2.1
    have hl : 1/2 ≤ |-(1-e)/(1-n*e)| := by
      have h0 := h.small.1
      have h1 := h.half
      rw [abs_div,abs_neg,abs_of_pos hne,abs_of_nonneg (by linarith : 0 ≤ 1-e),
        le_div_iff₀ hne]
      nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) h0.le]
    have h4 : 4 ≤ B.w (k+1) := by linarith [B.lo k,B.twice k]
    simp only [F,Matrix.mulVec,dotProduct,Matrix.map_apply,leftLift,Matrix.of_apply,
      Fin.cases_zero,← Finset.mul_sum,show ∀ x, Complex.ofRealHom x = (x:ℂ) from fun _ => rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs]
    have h1 := mul_le_mul hl hx (by norm_num) (abs_nonneg _)
    exact le_trans (by norm_num : (1:ℝ) ≤ 4*(1/2*(1/2))) (mul_le_mul h4 h1
      (by norm_num) (B.pos _).le)
  · rw [Matrix.mulVec,dotProduct]
    apply le_trans (norm_sum_le _ _)
    apply B.subsum
    intro j
    rw [norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (hx' j))
    simpa [F] using (h.left i j).trans (B.lo k)

end Regular

end Graviterra.Absorption.Small

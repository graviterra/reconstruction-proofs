module
public import TetraStereo.SmallCoeff

@[expose] public section
/-! Graviterra · Bounds on the two lifts and equalizers. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


theorem Scale.subsum (B : Scale (n+1)) {f : Fin n → ℝ} (h : ∀ i, f i ≤ B.w k) :
    ∑ i, f i ≤ B.w (k+1) := by
  apply le_trans (sum_le_sum (fun i _ => h i))
  have hn : (n:ℝ) ≤ (n+1:ℕ) := by simp
  simpa using (mul_le_mul_of_nonneg_right hn (B.pos k).le).trans (B.summation k)

namespace Regular
variable {e : ℝ} (h : Regular B k e)
include h

theorem mono {l : ℕ} (hl : k ≤ l) : Regular B l e :=
  ⟨h.small,h.half,h.halfn,h.low.trans (mul_le_mul_of_nonneg_right (B.mono hl) h.small.1.le)⟩

theorem laws : Close.Large B k (leftLaw n e) ∧ Close.Large B k (rightLaw n e) := by
  have he := h.small.1
  have hn := h.halfn
  have h1 : (n:ℝ)*e ≥ 0 := by positivity
  have h2 := h.half
  have h3 := B.lo k
  have h4 : 1 ≤ B.w k*(1-n*e) := by nlinarith
  have h5 : |1-n*e| ≤ B.w k := by rw [abs_of_nonneg (by linarith)];linarith
  have h6 : |e| ≤ B.w k := by rw [abs_of_pos he];linarith
  refine ⟨⟨fun i => ?_,fun i => ?_⟩,fun i => ?_,fun i => ?_⟩ <;>
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [leftLaw,rightLaw,h4,h5,h6,h.low,B.one]

theorem left (i j) : |leftLift n e i j| ≤ 2 := by
  have he := h.small.1
  have hn := h.halfn
  have h2 := h.half
  have ht : 0 < 1-n*e := by linarith
  refine Fin.cases ?_ (fun a => ?_) i
  · simp only [leftLift,Matrix.of_apply,Fin.cases_zero,abs_div,abs_neg,
      abs_of_pos ht,abs_of_nonneg (by linarith : 0 ≤ 1-e)]
    rw [div_le_iff₀ ht];linarith
  · have hx : e/(1-n*e) ≤ 1 := by rw [div_le_iff₀ ht];linarith
    have hh : 0 < e/(1-n*e) := div_pos he ht
    simp only [leftLift,Matrix.of_apply,Fin.cases_succ,abs_le]
    split <;> constructor <;> linarith

theorem right (hn : 2 ≤ n) (i j) : |rightLift n e i j| ≤ 1 := by
  have he := h.small.1
  have h2 := h.half
  obtain ⟨hp,hb⟩ := beta_small h.small
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h3 : beta n e ≤ 1 := by nlinarith
  refine Fin.cases ?_ (fun a => ?_) j
  · simp only [rightLift,Matrix.of_apply,Fin.cases_zero,abs_mul,abs_neg,
      abs_of_pos he,abs_of_pos (sub_pos.mpr hb)]
    nlinarith [mul_nonneg he.le (mul_nonneg (Nat.cast_nonneg n) hp.le)]
  · simp only [rightLift,Matrix.of_apply,Fin.cases_succ,abs_le]
    split <;> constructor <;> linarith

theorem table (hn : 2 ≤ n) (ha : |α| ≤ B.w k)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hz : ∀ i j, |Z i j| ≤ B.w k) (i j) :
    |realTable α e Z i j| ≤ B.w (k+4) := by
  have hw (t) : |(Z * rightLift n e) t j| ≤ B.w (k+1) := by
    rw [Matrix.mul_apply]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply B.subsum
    intro u
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.right hn _ _)).trans (hz _ _)
  simp only [realTable,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  apply le_trans (abs_add_le _ _)
  apply B.add
  · rw [Matrix.one_apply]
    split
    · rw [mul_one];exact ha.trans (B.mono (by omega))
    · simp [(B.pos _).le]
  · rw [Matrix.mul_apply]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply B.subsum
    intro t
    rw [abs_mul]
    exact B.mul ((h.left _ _).trans (B.lo _)) (hw _) (abs_nonneg _)

end Regular

end Graviterra.Absorption.Small

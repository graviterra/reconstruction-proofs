module
public import TetraStereo.SmallFrame

@[expose] public section
/-! Graviterra · Retaining a high probability of immediate absorption after rounding. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


def Focus (B : Scale (n+1)) (x : Vec n ℝ) : Prop :=
  1/2 ≤ x 0 ∧ ∀ i : Fin n, 16*B.w 0^2*x i.succ ≤ 1

def Favored (B : Scale (n+1)) (x : Vec n ℝ) : Prop :=
  1/4 ≤ x 0 ∧ ∀ i : Fin n, 8*B.w 0^2*x i.succ ≤ 1

theorem Focus.step {x y : Vec n ℝ} {ε : ℝ}
    (hx : Focus B x) (h : Close.Law ε B k x y)
    (he : 0 ≤ ε) (hs : ε*B.w (k+1) ≤ 1) :
    Favored B y := by
  have hp := B.pos k
  have h0 := B.pos 0
  have hw : 16*B.w 0^2*B.w k ≤ B.w (k+1) := by
    have h1 : 16 ≤ B.w k^4 := by
      exact (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) (B.lo _) _)
    have h2 := pow_le_pow_left₀ h0.le (B.mono (show 0 ≤ k by omega)) 2
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity)
      (by positivity)) hp.le)
    rw [← pow_add,←pow_succ]
    exact B.power _ (by omega)
  have hl := (mul_le_mul_of_nonneg_left hw he).trans hs
  rw [mul_left_comm] at hl
  constructor
  · have h4 : 4 ≤ 16*B.w 0^2 := by nlinarith [B.lo 0]
    have ht := (mul_le_mul_of_nonneg_right h4 (show 0 ≤ ε*B.w k by positivity)).trans hl
    linarith [hx.1,(abs_le.mp (h 0).d).2]
  · intro i
    have ht := (neg_le.mp (abs_le.mp (h i.succ).d).1)
    have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 16*B.w 0^2 by positivity)
    linarith [hx.2 i]

end Graviterra.Absorption.Small

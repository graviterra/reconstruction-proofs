module
public import TetraStereo.ContrastGrowth
/-! Graviterra · The global mixed difference estimate for LAWS. -/
open Finset Matrix Graviterra.Laws Graviterra.Absorption
open scoped Classical
@[expose] public noncomputable section
namespace Graviterra.Construction

theorem contrast_all {n : ℕ} {α : ℝ} (hn : 1 ≤ n) (ha : Irrational α)
    (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Table n) (x y : Index n → ℝ), (∀ i, 0 < x i) →
      (∀ i, 0 < y i) → (∀ j, j ≠ 0 → B (some j) (some j) = 0) →
      whole α B (physical 0) y → whole α (tr B) (physical 0) x →
      ∀ H : ℝ, (∀ i j, |(B i j:ℝ) - α * (physical 0 i j:ℝ)| ≤ H) →
      |(transform 0 B none none:ℝ)| ≤ C * H^(n+1) := by
  obtain ⟨c,ε,hc,he,h⟩ := contrast_cost hn ha hd
  let t := min c (ε^n)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨4/t,by positivity,fun B x y hx hy hz h₁ h₂ H hw => ?_⟩
  have hl : |(transform 0 B none none:ℝ)| ≤ 4*H := by
    simpa [extQ] using bound_entries hw none none
  have hp := (abs_nonneg _).trans (hw none none)
  rw [div_mul_eq_mul_div,le_div_iff₀ ht,mul_comm _ t]
  rcases hp.eq_or_lt with h0|hp
  · subst H
    simpa using mul_le_mul_of_nonneg_left hl ht.le
  rcases lt_or_ge H ε with hs|hs
  · exact (mul_le_mul_of_nonneg_right (min_le_left c (ε^n)) (abs_nonneg _)).trans
      (h B x y hx hy hz h₁ h₂ H hp hs hw).2.2.2
  have hu : t ≤ H^n := (min_le_right _ _).trans (pow_le_pow_left₀ he.le hs _)
  exact (mul_le_mul hu hl (abs_nonneg _) (by positivity)).trans (by rw [pow_succ];apply le_of_eq;ring)

end Graviterra.Construction

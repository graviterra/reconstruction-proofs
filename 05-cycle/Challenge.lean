module

public import Mathlib.Analysis.Convex.StdSimplex

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Graviterra · Exact delay 31 for consecutive weights two through six
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
namespace Graviterra.Delay
open Finset
theorem consecutive_cycle :
    let q : Fin 5 → Fin 5 → ℕ :=
      ![![0,2,0,0,6], ![2,0,3,0,0], ![0,3,0,4,0], ![0,0,4,0,5], ![6,0,0,5,0]]
    let legal (J : Type) [Fintype J] (g : Fin 5 → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let w : Fin 5 → ℕ := ![1,3,14,1,12]
    (∃ g : Fin 5 → Fin 5 → ℝ, legal (Fin 5) g ∧
      (∑ j, w j) = 31 ∧ ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
    (∀ (J : Type) [Fintype J] (g : Fin 5 → J → ℝ), legal J g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → 31 ≤ ∑ j, w j) := by
  sorry
end Graviterra.Delay

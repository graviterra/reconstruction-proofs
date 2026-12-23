module
public import TetraStereo.Combined
public import TetraStereo.SeedTwo

@[expose] public section
/-!
# Graviterra · The sharp first-win tradeoff
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ceiling
open Finset
open Graviterra.Extension
set_option maxHeartbeats 900000

theorem sharp_rank (d r N : ℕ) (dim : 4 ≤ d) (time : 9*d+20 ≤ N) (low : 1 ≤ r) (high : r ≤ d) :
    Realized (↑N+1) d (2^d-1-r) r ∧
    ∀ {I J : Type} [Fintype I] [Fintype J], Fintype.card J = d → ∀ v : I → J → ℝ,
    let cost (w : J → ℕ) := ∑ j, w j
    let gain (i : I) (w : J → ℕ) := ∑ j, (w j : ℝ) * v i j
    let next : Set (J → ℝ) :=
      {x | ∃ w : J → ℕ, cost w = N+1 ∧ (∀ i, 0 < gain i w) ∧
        x = fun j => (w j : ℝ)}
    (∀ w : J → ℕ, 0 < cost w → cost w ≤ N → ¬ ∀ i, 0 < gain i w) →
    (∀ i, ∃ w : J → ℕ, 0 < cost w ∧ cost w ≤ N ∧ ∀ k, k ≠ i → 0 < gain k w) →
    r ≤ Module.finrank ℝ (Submodule.span ℝ next) → Fintype.card I ≤ 2^d-1-r := by
  constructor
  · apply all_ranks dim (by omega) _ _ _ _ r low high
    · intro n lo hi
      exact one_seed _ _ _ lo (by omega)
    · exact seed_two _ _ (by omega)
    · exact rank_two _ _ (by omega)
    · exact rank_three _ _ (by omega)
  · intro I J _ _ dj v
    exact ceiling_upper d r N dj v

#print axioms sharp_rank

end Graviterra.Ceiling

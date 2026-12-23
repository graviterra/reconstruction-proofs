module
public import TetraStereo.Maximal
public import TetraStereo.Upper
public import TetraStereo.RankTwo
public import TetraStereo.RankThree

@[expose] public section
/-!
# Graviterra · Parity descent and a sharp rank frontier
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ceiling
open Finset
open Graviterra.Extension
set_option maxHeartbeats 900000

theorem configurations (J : Type) [Fintype J] :
    ∃ (A : Set (Pt J)) (w : Pt J),
      A.Finite ∧ 0 ∈ A ∧ w ∈ A ∧ w ≠ 0 ∧
      Nat.card {x : Pt J // x ∈ A ∧ x ≠ 0 ∧ x ≠ w} = 2^(5+Fintype.card J)-2 ∧
      (∀ x : Pt J, ∃ p ∈ A, ∃ y : Pt J, y+y = x+p) ∧
      (∀ x, Hull A x → x ∈ A) ∧
      (∀ x ∈ A, x ≠ 0 → x ≠ w → ∃ f : Pt J →ₗ[ℤ] ℤ, f x = 0 ∧
        ∀ z ∈ A, z ≠ 0 → z ≠ x → 0 < f z) := by
  exact ⟨D J,q J,population,zero_mem,q_mem,q_ne,card_contacts,pairs,lattice_empty population,
    fun x h n e => exposed_rays population ⟨x,h,n,e⟩⟩

theorem ceiling_upper (d r N : ℕ) {I J : Type} [Fintype I] [Fintype J]
    (dim : Fintype.card J = d) (v : I → J → ℝ) :
    let cost (w : J → ℕ) := ∑ j, w j
    let gain (i : I) (w : J → ℕ) := ∑ j, (w j : ℝ) * v i j
    let next : Set (J → ℝ) :=
      {x | ∃ w : J → ℕ, cost w = N+1 ∧ (∀ i, 0 < gain i w) ∧
        x = fun j => (w j : ℝ)}
    (∀ w : J → ℕ, 0 < cost w → cost w ≤ N → ¬ ∀ i, 0 < gain i w) →
    (∀ i, ∃ w : J → ℕ, 0 < cost w ∧ cost w ≤ N ∧ ∀ k, k ≠ i → 0 < gain k w) →
    r ≤ Module.finrank ℝ (Submodule.span ℝ next) → Fintype.card I ≤ 2^d-1-r := by
  intro cost gain next hide drop hr
  have h := (rank_budget v N hide drop).2.1
  rw [dim] at h
  exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hr _).trans h)

#print axioms configurations
#print axioms ceiling_upper

end Graviterra.Ceiling

module
public import TetraStereo.Table
public import Mathlib.Algebra.Module.Prod
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
# Graviterra · The signed cube family in dimension five and higher
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Ceiling
open Finset

abbrev Pt (J : Type) := Head × (J → ℤ)
variable {J : Type}
def q (J : Type) : Pt J := (p ⟨30,by decide⟩,0)
def good (i : Label) (t : J → ℤ) :=
  i.val < 34 ∧ (∀ j, t j = 0 ∨ t j = sign i) ∧
  (frozen i → ∀ j, t j = 0) ∧ (31 ≤ i.val → ∃ j, t j ≠ 0)
def D (J : Type) : Set (Pt J) :=
  {x | x = 0 ∨ ∃ i : Label, x.1 = p i ∧ good i x.2}
def Contact (J : Type) := {x : Pt J // x ∈ D J ∧ x ≠ 0 ∧ x ≠ q J}

def Hull (A : Set (Pt J)) (x : Pt J) :=
  ∀ f : Pt J →ₗ[ℤ] ℤ, ∀ b : ℤ, (∀ y ∈ A, b ≤ f y) → b ≤ f x

theorem zero_mem : (0 : Pt J) ∈ D J := Or.inl rfl
theorem q_mem : q J ∈ D J := by
  exact Or.inr ⟨30,rfl,by decide,fun _ => Or.inl rfl,fun _ _ => rfl,fun h => by omega⟩
theorem q_ne : q J ≠ 0 := by
  intro e
  exact (by decide : p 30 1 ≠ 0) (congrArg (fun x => x.1 1) e)

variable [Fintype J]

end Graviterra.Ceiling

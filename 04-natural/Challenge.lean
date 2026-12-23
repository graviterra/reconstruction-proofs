module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ}

def cost (c : J → ℕ) := ∑ j, c j

def Word (J : Type*) [Fintype J] (N : ℕ) :=
  { c : J → ℕ // 0 < cost c ∧ cost c ≤ N }

def total (v : J → ℝ) (c : J → ℕ) : ℝ := ∑ j, (c j : ℝ) * v j

end Replication.FiniteBudget
end

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- A gain row is the root score minus a rival's score. -/
def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

end Graviterra.Uniform
end

/-!
# Graviterra · Finite natural scores and permanent domination
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Scores
open Finset Replication.FiniteBudget Graviterra.Uniform
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- Total score of an integer count word under a natural row. -/
def score (v x : D → ℕ) := ∑ j, x j * v j

theorem natural (g : I → D → ℝ) (N : ℕ) :
    ∃ (r : D → ℕ) (s : I → D → ℕ), ∀ i, ∀ w : Word D N,
      (0 < total (g i) w.val → score (s i) w.val < score r w.val) ∧
      (total (g i) w.val ≤ 0 → score r w.val < score (s i) w.val) := by
  sorry

theorem realize (g : I → D → ℝ) (premise : Premise N g) :
    ∃ (r : D → ℕ) (s : I → D → ℕ),
      (∀ w : Word D N, ∃ i, score r w.val < score (s i) w.val) ∧
      (∀ i, ∃ w : Word D N, score r w.val < score (s i) w.val ∧
        ∀ j, j ≠ i → score (s j) w.val < score r w.val) ∧
      (∀ q : D → ℕ, cost q = N+1 → (∀ i, 0 < total (g i) q) →
        ∀ i, score (s i) q < score r q) := by
  sorry

theorem permanent (g : I → D → ℝ) [Nonempty I] :
    (∀ w : D → ℕ, 0 < cost w → ∃ i, total (g i) w ≤ 0) ↔
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      ∀ j, ∑ i, t i * g i j ≤ 0 := by
  sorry

theorem domination (r : D → ℝ) (s : I → D → ℝ) [Nonempty I] :
    (∀ w : D → ℕ, 0 < cost w → ∃ i, total r w ≤ total (s i) w) ↔
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      ∀ j, r j ≤ ∑ i, t i * s i j := by
  sorry

theorem stabilize (s : I → D → ℝ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ (i : I) (A : Finset I),
      (∀ x : Word D m, ∃ j ∈ A, total (s i) x.val ≤ total (s j) x.val) ↔
      ∀ x : D → ℕ, 0 < cost x → ∃ j ∈ A, total (s i) x ≤ total (s j) x := by
  sorry

end Graviterra.Scores

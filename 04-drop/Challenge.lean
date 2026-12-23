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

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Option

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Prod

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

/-!
# Graviterra · The finite premise problem and a win at the next budget
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- A gain row is the root score minus a rival's score. -/
def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

/-- Each rival has a private strict win. The root wins on a word of cost exactly N+1. -/
def Exits (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, total (g i) x.val < 0 ∧
    ∀ j, j ≠ i → 0 < total (g j) x.val) ∧
  ∃ q : D → ℕ, cost q = N+1 ∧ ∀ i, 0 < total (g i) q

def H (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Premise N g}

def J (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Exits N g}

end Graviterra.Uniform
end

namespace Graviterra.Four
open Graviterra.Uniform
theorem four_upper : H 4 3 ≤ 12 ∧ H 4 4 ≤ 11 := by
  sorry

theorem witnessed :
    4 ≤ J 4 1 ∧ 7 ≤ J 4 2 ∧ 12 ≤ J 4 3 ∧ 11 ≤ J 4 4 ∧
    12 ≤ J 4 5 ∧ 12 ≤ J 4 6 ∧ 13 ≤ J 4 7 ∧ 12 ≤ J 4 8 ∧
    13 ≤ J 4 9 ∧ 13 ≤ J 4 10 ∧ 13 ≤ J 4 11 := by
  sorry

theorem first_drop :
    J 4 3 = 12 ∧ H 4 3 = 12 ∧ J 4 4 = 11 ∧ H 4 4 = 11 := by
  sorry

theorem at5 : H 4 5 ≤ 12 := by
  sorry

theorem recovery : J 4 5 = 12 ∧ H 4 5 = 12 := by
  sorry

end Graviterra.Four

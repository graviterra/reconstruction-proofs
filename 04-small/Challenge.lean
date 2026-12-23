module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Lattice.Nat
@[expose] public section
/-!
# Graviterra · Minimal spare capacity panel sizes in small lists
Michael J Reale, Ph.D. and ChatGPT Astra (AI) 
-/
noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def covers (H : (D → ℕ) → ℝ) (E : Set (D → ℕ)) (B : Finset (D → ℝ)) :=
  (∀ x ∈ B, ∀ w ∈ E, eval x w ≤ H w) ∧ (∀ w ∈ E, ∃ x ∈ B, eval x w = H w)

def strictAt (A : Finset (D → ℝ)) (a : D → ℝ) (w : D → ℕ) :=
  ∀ x ∈ A, x ≠ a → eval x w < eval a w

end Graviterra.Capacity
namespace Graviterra.Facets
open Finset Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 900000

def CompletePanel (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ x, (∀ w ∈ E, eval x w ≤ H w) → ∀ v, eval x v ≤ H v

def Determines (H : (D → ℕ) → ℝ) (m : ℕ) (E : Finset (D → ℕ)) :=
  ∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B

end Graviterra.Facets
end
namespace Graviterra.Cyclic

def F (d p : ℕ) : ℕ :=
  let j := d / 2
  if d % 2 = 0 then (p-j).choose j + (p-j-1).choose (j-1)
  else 2 * (p-j-1).choose j

noncomputable def threshold (d k : ℕ) : ℕ := sInf {p | d ≤ p ∧ k+1 ≤ F d p}

end Graviterra.Cyclic
noncomputable section
namespace Graviterra.Facets
open Finset Module Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}
set_option maxHeartbeats 900000

def point (i : D) := fun j : D => if j = i then (-1:ℝ) else 0

theorem basic_cost (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (full : CompletePanel H E) :
    (if A.card ≤ 1 then Fintype.card D else Fintype.card D + 1) ≤ E.card := by
  sorry

theorem sharp_example (S : Finset D) (ne : S.Nonempty) :
    ∃ (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)), covers H Set.univ (S.image point) ∧
      (∀ a ∈ S.image point, ∃ w, strictAt (S.image point) a w ∧ ∀ j, 0 < w j) ∧
      CompletePanel H E ∧ E.card ≤ (if S.card ≤ 1 then Fintype.card D else Fintype.card D+1) := by
  sorry

theorem spare_minima [Nontrivial D] [DecidableEq D] {k m : ℕ}
    (positive : 0 < k) (small : k ≤ Fintype.card D) (spare : k < m) :
    IsLeast {n | ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ Determines H m E ∧ E.card = n}
      (k + threshold (Fintype.card D) k) := by
  sorry

end Graviterra.Facets
end

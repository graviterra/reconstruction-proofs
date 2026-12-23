module
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions
/-!
# Graviterra · Exact measurement counts under ties
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def high (A : I → D → ℝ) (i : I) (p : D → ℕ) :=
  ∀ k, k ≠ i → eval (A k) p < eval (A i) p
end Graviterra.Capacity
end
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {D : Type} [Fintype D]

def vector (p : D → ℕ) (j : D) := (p j : ℝ)

def dim (U : Set (D → ℕ)) : ℕ := finrank ℝ (Submodule.span ℝ (vector '' U))

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {I D : Type} [Fintype I] [Fintype D]

def same {J : Type} (B : J → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  (∀ j, eval (B j) w ≤ H w) ∧ ∃ j, eval (B j) w = H w

def Determines (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ w ∈ E, same B H w) → ∃ e : I ≃ J, ∀ i, B (e i) = A i

def Forces (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ),
    (∀ w ∈ E, same B H w) → ∀ i, ∃ j, B j = A i

def shared (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  ∃ i j, i ≠ j ∧ eval (A i) w = H w ∧ eval (A j) w = H w

def active (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (U : Finset (D → ℕ)) (i : I) :=
  {w | w ∈ U ∧ eval (A i) w = H w}

def payment (d r : ℕ) := d-r + if 0 < r then 1 else 0

def total (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (U : Finset (D → ℕ)) :=
  U.card + ∑ i, payment (Fintype.card D) (dim (active A H U i))

def joint (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (U : Finset (D → ℕ)) :=
  U.card + ∑ i, (Fintype.card D - dim (active A H U i) + 1)

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Ties
open Finset Capacity
variable {D : Type} [Fintype D] (A : Bool → D → ℝ)

def equalWords := {w | eval (A false) w = eval (A true) w}
def pairMax (w : D → ℕ) := max (eval (A false) w) (eval (A true) w)

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Ties
open Finset Capacity
open scoped Classical
variable {I D : Type} [Fintype D] (A : I → D → ℝ) (H : (D → ℕ) → ℝ)

def winners (p : D → ℕ) := {i | eval (A i) p = H p}
def group (C : Set I) := {p | shared A H p ∧ winners A H p = C}
def part (U : Finset (D → ℕ)) (C : Set I) := U.filter fun p => winners A H p = C

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Ties.Switch
open Finset Capacity

def word (a b : ℕ) (j : Bool) := if j then b else a
def basis (i j : Bool) : ℝ :=
  if i then (if j then Real.sqrt 2 else 0) else (if j then 0 else 1)
def shorter (i j : Bool) : ℝ :=
  if i then basis true j else (if j then -1 else 1)
def probes : Finset (Bool → ℕ) := {word 1 0,word 0 1,word 2 1,word 1 2}
def resolves (n : ℕ) :=
  ∀ (J : Type) [Fintype J] (B : J → Bool → ℝ), Fintype.card J ≤ 2 →
    (∀ a b, a+b ≤ n → same B (pairMax basis) (word a b)) →
    ∃ e : Bool ≃ J, ∀ i, B (e i) = basis i
end Graviterra.Ties.Switch
end
noncomputable section
namespace Graviterra.Ties
open Finset Capacity Switch

/-- Exact measurement counts under ties, finite-pool reduction, simultaneous
attainment of both worst-case bounds and the universal planar count. -/
theorem measurement_counts {D : Type} [Fintype D] [Nontrivial D] :
    ((∀ i j : ℕ, 0 < i + j → (i : ℝ) ≠ j * Real.sqrt 2) ∧
    Determines basis (pairMax basis) probes ∧
    (∀ a b, a+b ≤ 2 → same shorter (pairMax basis) (word a b)) ∧
    ∀ n, resolves n ↔ 3 ≤ n) ∧
    (∀ (A : Bool → D → ℝ), (∀ i, ∃ p, high A i p) →
      IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A (pairMax A) E ∧ E.card = n}
        (min (2 * Fintype.card D) (2 * Fintype.card D - dim (equalWords A) + 2)) ∧
      ((∀ i j, ∃ t : ℚ, A i j = (t : ℝ)) →
        dim (equalWords A) + 1 = Fintype.card D ∧
        (4 ≤ Fintype.card D → IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A (pairMax A) E ∧ E.card = n}
          (Fintype.card D + 3)))) ∧
    (∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ (A : I → D → ℝ) (H : (D → ℕ) → ℝ),
        (∀ p, same A H p) ∧ (∀ i, ∃ p, high A i p) ∧
        IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A H E ∧ E.card = n}
          (Fintype.card I * Fintype.card D) ∧
        IsLeast {n | ∃ E, 0 ∉ E ∧ Forces A H E ∧ E.card = n}
          (Fintype.card I * (Fintype.card D+1))) ∧
    ∀ (I : Type) [Fintype I] (A : I → D → ℝ) (H : (D → ℕ) → ℝ),
      (∀ p, same A H p) → (∀ i, ∃ p, high A i p) →
      (∃ m, IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A H E ∧ E.card = n} m ∧
        IsLeast {n | ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ total A H U = n} m ∧
        m ≤ Fintype.card I * Fintype.card D ∧ (Fintype.card D = 2 → m = 2*Fintype.card I)) ∧
      (∃ c, IsLeast {n | ∃ E, 0 ∉ E ∧ Forces A H E ∧ E.card = n} c ∧
        IsLeast {n | ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ joint A H U = n} c ∧
        c ≤ Fintype.card I * (Fintype.card D+1)) ∧
      (∃ P : Finset (D → ℕ), (∀ p ∈ P, shared A H p) ∧
        (∀ C, (part A H P C).card ≤ dim (group A H C)) ∧
        ∀ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) →
          ∃ V ⊆ P, V.card ≤ U.card ∧ (∀ i, dim (active A H U i) ≤ dim (active A H V i)) ∧
            total A H V ≤ total A H U ∧ joint A H V ≤ joint A H U) := by
  sorry
end Graviterra.Ties
end

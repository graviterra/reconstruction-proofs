module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Graviterra · Sharpness of the doubling theorem. -/
@[expose] public section
noncomputable section
namespace Replication.FiniteBudget
open Finset
variable {I J : Type*} [Fintype J] {N : ℕ}

def cost (c : J → ℕ) := ∑ j, c j

end Replication.FiniteBudget

namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def high (A : I → D → ℝ) (i : I) (p : D → ℕ) :=
  ∀ k, k ≠ i → eval (A k) p < eval (A i) p
end Graviterra.Capacity

namespace Graviterra.Ties
open Finset Module Capacity
variable {D : Type} [Fintype D]

def vector (p : D → ℕ) (j : D) := (p j : ℝ)

def dim (U : Set (D → ℕ)) : ℕ := finrank ℝ (Submodule.span ℝ (vector '' U))

end Graviterra.Ties

namespace Graviterra.Budgets
open Finset Module Capacity Ties Filter Replication.FiniteBudget
open scoped Classical

variable {D I J : Type} [Fintype D] [Fintype I] [Fintype J]
variable {A : I → D → ℝ} {B : J → D → ℝ} {H : (D → ℕ) → ℝ} {N : ℕ}

def Records (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (p : D → ℕ) : Prop :=
  (∀ i, eval (A i) p ≤ H p) ∧ ∃ i, eval (A i) p = H p

def active (a : D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) :=
  {p | cost p ≤ N ∧ eval a p = H p}

def Ready (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) : Prop :=
  ∀ i, (∃ p, cost p ≤ N ∧ high A i p) ∧ dim (active (A i) H N) = Fintype.card D

def Known (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ p, cost p ≤ N → Records B H p) → ∃ e : I ≃ J, ∀ i, B (e i) = A i

end Graviterra.Budgets

namespace Graviterra.Double
open Finset Replication.FiniteBudget Graviterra.Capacity Graviterra.Budgets

def C (n b x y : ℤ) : ℤ := 2*n*(|x|+|y|)-2*b

abbrev Ix := (Bool × Bool) ⊕ Bool
abbrev Pt := Fin 4 → ℕ
abbrev Row := Fin 4 → ℝ

def sgn (i : Bool) : ℤ := if i then 1 else -1
def side (d : Bool) (x y : ℤ) : ℤ := if d then x-y else x+y
def other (d i : Bool) : ℤ := if d then -sgn i else sgn i

def grow (a b r : ℤ) : Row :=
  ![((a+r : ℤ) : ℝ),((b+r : ℤ) : ℝ),((-a-b+r : ℤ) : ℝ),(r : ℝ)]

def profiles (n : ℕ) (d : Bool) : Ix → Row
  | .inl (i,j) => grow (2*n*sgn i) (2*n*sgn j) (-2)
  | .inr i => grow (sgn i) (other d i) 0

def projX (p : Pt) : ℤ := (p 0 : ℤ) - p 2
def projY (p : Pt) : ℤ := (p 1 : ℤ) - p 2

def height (n : ℕ) (d : Bool) (p : Pt) : ℝ :=
  (↑(max (C n (cost p) (projX p) (projY p)) |side d (projX p) (projY p)|) : ℝ)


theorem maxima (n : ℕ) (d : Bool) (p : Pt) : Records (profiles n d) (height n d) p := by
  sorry

theorem six_ready (n : ℕ) (hn : 12 ≤ n) (d : Bool) :
    Ready (profiles n d) (height n d) n := by
  sorry

theorem agreement (n : ℕ) (hn : 12 ≤ n) (p : Pt) (hp : cost p < 2*n) :
    height n false p = height n true p := by
  sorry

theorem disagreement (n : ℕ) (hn : 12 ≤ n) :
    ∃ p, cost p = 2*n ∧ height n false p = 2 ∧ height n true p = 0 := by
  sorry

theorem exact_ratio (n : ℕ) (hn : 12 ≤ n) (d : Bool) :
    Fintype.card Ix = 6 ∧
    IsLeast {R | Ready (profiles n d) (height n d) R} n ∧
    IsLeast {L | Known (profiles n d) (height n d) L} (2*n) := by
  sorry

end Graviterra.Double
end

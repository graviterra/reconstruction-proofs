module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Graviterra · Four-probe budgets and the third table. -/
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

namespace Replication.Descent
variable {J K I : Type*} [Fintype J] [Fintype K]
def value (c x : J → ℤ) : ℤ := ∑ j, c j * x j

def adjust (L : ℤ) (g c : J → ℤ) (u : ℤ) : J → ℤ :=
  fun j => L * g j - u * c j

end Replication.Descent

namespace Replication.Fourteen
open Replication.Descent
abbrev P := Fin 4 → ℤ

def row (a b c d : ℤ) : P := ![a, b, c, d]

def digits : Fin 16 → P :=
  ![row 7 4 2 6, row 8 5 2 7, row 10 7 3 9, row 10 7 3 8,
    row 6 4 1 5, row 10 6 3 8, row 8 5 2 6, row 9 6 2 7,
    row 7 5 2 6, row 9 6 3 8, row 11 6 3 9, row 11 7 2 9,
    row 11 7 3 8, row 6 4 2 5, row 11 7 3 9, row 0 0 0 0]

def contacts (i : Fin 14) : P := digits (i.castLE (by decide))
def q : P := digits 14
def D : Set P := Set.range digits

def gain : Fin 14 → P :=
  ![row 2 3 (-1) (-4), row 5 2 3 (-8), row 4 (-1) 1 (-4),
    row 1 (-4) (-2) 3, row 0 (-1) 4 0, row (-4) 5 (-10) 5,
    row (-13) 8 8 8, row 0 (-8) 3 6, row 4 (-6) 1 0,
    row 3 1 (-3) (-3), row (-3) 4 0 1, row (-10) 7 8 5,
    row (-1) (-1) (-2) 3, row 0 0 (-5) 2]

def dot (r x : P) := r 0 * x 0 + r 1 * x 1 + r 2 * x 2 + r 3 * x 3

def ones : P := row 1 1 1 1
def len (x : P) := value ones x

variable (a b c : ℕ)

def tilt (x : P) : ℤ := a * x 0 + b * x 1 + c * x 2

def move (x : P) : P := row (x 0) (x 1) (x 2) (x 3 + tilt a b c x)
def back (x : P) : P := row (x 0) (x 1) (x 2) (x 3 - tilt a b c x)
def shifted (g : P) : P :=
  row (g 0 - a * g 3) (g 1 - b * g 3) (g 2 - c * g 3) (g 3)

def T : ℤ := 30 + 11 * (a : ℤ) + 7 * b + 3 * c

def priority (i : Fin 14) : ℤ := i.val + 1
def mult : ℤ := 14 * T a b c + 1
def score (i : Fin 14) : P := adjust (mult a b c) (shifted a b c (gain i)) ones (priority i)

end Replication.Fourteen

namespace Graviterra.Smooth
open Replication.Fourteen (P row)
def q : P := row 3 7 9 11

def deficit (k : Fin 3) : Fin 14 → P :=
  ![row 1 0 0 0, row 0 1 0 0, row 1 1 2 2, row 0 0 1 0, row 1 2 3 4, row 0 1 1 2,
    (if k = 2 then row 1 3 3 4 else row 1 1 1 2), row 0 0 0 1,
    (if k = 0 then row 1 0 0 1 else row 1 2 2 3), row 2 3 4 5, row 1 3 4 5,
    row 0 0 1 1, row 1 2 3 3, row 0 1 1 1]

def contact (k : Fin 3) (i : Fin 14) : P := q - deficit k i

def digit (k : Fin 3) (i : Fin 16) : P :=
  if h : i.val < 14 then contact k ⟨i.val,h⟩ else if i.val = 14 then q else 0

def D (k : Fin 3) : Set P := Set.range (digit k)

end Graviterra.Smooth

namespace Graviterra.Onset
open Replication.FiniteBudget Replication.Fourteen Replication.Descent Finset
open Graviterra.Uniform (Exits)
open scoped Classical

def reorder (x : P) : P := row (x ⟨2,by decide⟩) (x ⟨1,by decide⟩) (x ⟨3,by decide⟩) (x ⟨0,by decide⟩)

def reindex : Fin 16 → Fin 16 := ![⟨6,by decide⟩,
    ⟨8,by decide⟩,
    ⟨7,by decide⟩,
    ⟨11,by decide⟩,
    ⟨9,by decide⟩,
    ⟨13,by decide⟩,
    ⟨12,by decide⟩,
    ⟨2,by decide⟩,
    ⟨4,by decide⟩,
    ⟨5,by decide⟩,
    ⟨1,by decide⟩,
    ⟨0,by decide⟩,
    ⟨3,by decide⟩,
    ⟨10,by decide⟩,
    ⟨14,by decide⟩,
    ⟨15,by decide⟩]

def rowReal (a b c : ℕ) (i : Fin 14) (j : Fin 4) : ℝ := score a b c i j


theorem third_table :
    Function.Bijective reindex ∧
    (∀ i, reorder (digits i) = Smooth.digit 2 (reindex i)) ∧
    reorder q = Smooth.q ∧ reorder '' D = Smooth.D 2 := by
  sorry

theorem offset_spectrum (N : ℕ) :
    (∃ a b c : ℕ, N = 29 + 11*a + 7*b + 3*c) ↔
    N = 29 ∨ N = 32 ∨ N = 35 ∨ N = 36 ∨ 38 ≤ N := by
  sorry

theorem explicit_exit (N a b c : ℕ) (he : N = 29 + 11*a + 7*b + 3*c) :
    Exits N (rowReal a b c) := by
  sorry

theorem shifted_floor (a b c : ℕ) (x : P) (pos : 0 < len x)
    (win : ∀ i, 0 ≤ value (score a b c i) x) : ∀ j, move a b c q j ≤ x j := by
  sorry

theorem upper_four (N : ℕ) : Uniform.H 4 N ≤ 14 := by
  sorry

theorem four_onset (N : ℕ) (h : N = 29 ∨ N = 32 ∨ N = 35 ∨ N = 36 ∨ 38 ≤ N) :
    Uniform.J 4 N = 14 ∧ Uniform.H 4 N = 14 := by
  sorry

/-- For each budget, compare the two rival counts. At every budget in the
offset family, the bound is an attained maximum in both classes. -/
theorem rival_maxima (N : ℕ) :
    Uniform.J 4 N ≤ Uniform.H 4 N ∧ Uniform.H 4 N ≤ 14 ∧
    ((N = 29 ∨ N = 32 ∨ N = 35 ∨ N = 36 ∨ 38 ≤ N) →
      IsGreatest {n : ℕ | ∃ g : Fin n → Fin 4 → ℝ, Uniform.Premise N g} 14 ∧
      IsGreatest {n : ℕ | ∃ g : Fin n → Fin 4 → ℝ, Exits N g} 14) := by
  sorry

end Graviterra.Onset
end

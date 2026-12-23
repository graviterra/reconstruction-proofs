module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.BigOperators.Module
@[expose] public section
noncomputable section
/-!
# Graviterra · The size of two grids and future first-win counts
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The tables are extracted from the reconstruction archive's ceiling.py.
The inequalities for all future winners include arbitrarily many tail coordinates.
-/

namespace Graviterra.Ceiling
abbrev Head := Fin 5 → ℤ
abbrev Label := Fin 36
def p : Fin 36 → Head := ![
  ![1, 1, 1, 0, 0],
  ![1, 1, 2, 0, 0],
  ![2, 1, 3, 1, 1],
  ![1, 2, 2, 2, 2],
  ![0, 1, 2, 0, 0],
  ![1, 2, 1, 1, 1],
  ![0, 2, 1, 1, 1],
  ![0, 2, 2, 1, 1],
  ![1, 1, 2, 1, 1],
  ![2, 1, 2, 1, 1],
  ![1, 2, 1, 0, 0],
  ![0, 2, 3, 0, 0],
  ![0, 3, 1, 2, 2],
  ![1, 1, 1, 1, 1],
  ![1, 1, 1, 1, 0],
  ![1, 1, 2, 1, 0],
  ![1, 2, 2, 2, 1],
  ![1, 2, 2, 1, 0],
  ![1, 1, 1, 0, 1],
  ![0, 2, 1, 1, 2],
  ![1, 1, 2, 0, 1],
  ![0, 2, 1, 0, 1],
  ![0, 2, 2, 1, 2],
  ![0, 2, 2, 0, 1],
  ![2, 1, 2, 1, 2],
  ![1, 2, 1, 1, 2],
  ![2, 1, 2, 0, 1],
  ![1, 2, 1, 0, 1],
  ![0, 3, 1, 2, 3],
  ![2, 1, 3, 1, 2],
  ![1, 2, 2, 1, 1],
  ![0, 2, 1, 0, 2],
  ![0, 2, 2, 0, 2],
  ![2, 1, 2, 0, 2],
  ![0, 1, 1, 0, 1],
  ![0, 2, 3, 0, 1]]
def sign : Label → ℤ := ![1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1]
def frozen (i : Label) : Prop := i = 4 ∨ i = 11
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

end Graviterra.Ceiling
open Finset
namespace Graviterra.Grids
open Graviterra.Ceiling
variable {J : Type}

theorem future [Fintype J] (A : Set (Pt J)) (finite : A.Finite)
    (strict : Pt J → Prop) (q : Pt J)
    (step : ∀ x, strict x → ∃ p ∈ A, ∃ y, strict y ∧ y + y = x + p)
    (finish : ∀ x, strict x → Hull A x → x = q)
    {I : Type} (counts : Pt J →ₗ[ℤ] (I → ℤ)) (dom : ∀ p ∈ A, counts p ≤ counts q)
    (x : Pt J) (hx : strict x) : counts q ≤ counts x := by
  sorry

def grid (d n : ℕ) := Nat.card {x : Fin d → ℕ // ∑ i, x i = n}
def old (d n : ℕ) := Nat.card {x : Fin d → ℕ // 0 < ∑ i, x i ∧ ∑ i, x i ≤ n}

theorem sizes (d n : ℕ) :
    grid d n = (d+n-1).choose n ∧ old d n + 1 = (d+n).choose n := by
  sorry

theorem examples : old 6 10 = 8007 ∧ grid 6 11 = 4368 ∧ old 4 29 = 40919 ∧ grid 4 30 = 5456 := by
  sorry

def r₁ (x : Head) := 2*x 0 + 4*x 1 + x 2 - x 3
def r₂ (x : Head) := x 0 + 2*x 1 + x 2
def r₃ (x : Head) := x 0 + x 1
def r₄ (x : Head) := 2*x 0 + 3*x 1 + x 2 - x 3
def r₅ (x : Head) := r₁ x + r₂ x + r₄ x + (x 4 - x 3)

abbrev Axis (J : Type) := Fin 5 ⊕ J
abbrev Y (J : Type) := Axis J → ℤ

variable (a b c : ℤ)

def forward : Pt J →ₗ[ℤ] Y J where
  toFun x := Sum.elim
    ![r₁ x.1,r₂ x.1,r₃ x.1,r₄ x.1,r₅ x.1 + a*r₁ x.1 + b*r₂ x.1 + c*r₃ x.1]
    (fun j => r₄ x.1 + x.2 j)
  map_add' x y := by
    funext i
    rcases i with i|j
    · fin_cases i <;> simp [r₅,r₄,r₃,r₂,r₁] <;> ring
    · simp [r₄]; ring
  map_smul' d x := by
    funext i
    rcases i with i|j
    · fin_cases i <;> simp [r₅,r₄,r₃,r₂,r₁] <;> ring
    · simp [r₄]; ring
theorem fifth :
    (∀ i : Label, i.val < 34 → 14 ≤ r₅ (p i) ∧ r₅ (p i) ≤ 27) ∧
    (∃ i : Label, i.val < 34 ∧ r₅ (p i) = 14) ∧ r₅ (q Empty).1 = 27 := by
  sorry

theorem every_win (J : Type) [Fintype J] (na : 0 ≤ a) (nb : 0 ≤ b) (nc : 0 ≤ c) :
    ∃ g : Contact J → Pt J →ₗ[ℤ] ℤ, (∀ u, g u u.val = 0) ∧
      (∀ u v : Contact J, u ≠ v → 0 < g u v.val) ∧ (∀ u, 0 < g u (q J)) ∧
      ∀ x, (∀ u, 0 < g u x) → forward a b c (q J) ≤ forward a b c x := by
  sorry

end Graviterra.Grids

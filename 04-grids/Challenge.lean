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
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sum
@[expose] public section
noncomputable section
/-!
# Graviterra · Parity transversals and the second optimum in open lattice cones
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

namespace Graviterra.Basins
open Finset
open scoped Classical

variable {E : Type} [AddCommGroup E] {A : Set E} {T : E → E}

/-- On a lattice these two identities say exactly that A is a complete
system of distinct parity representatives, with its midpoint map T. -/
def Rule (A : Set E) (T : E → E) : Prop :=
  (∀ x, T x + T x - x ∈ A) ∧ ∀ y, ∀ a ∈ A, T (y + y - a) = y

def Hull (A : Set E) (x : E) : Prop :=
  ∀ f : E →ₗ[ℤ] ℤ, ∀ b : ℤ, (∀ y ∈ A, b ≤ f y) → b ≤ f x

def readBack : List A → E → E
  | [], x => x
  | a::w, x => readBack w x + readBack w x - a.val

def value : List A → E
  | [] => 0
  | a::w => value w + value w + a.val

def Reduced (w : List A) (a : A) : Prop := ∀ v : List A, w ≠ v ++ [a]

def Rigid (A : Set E) : Prop :=
  ∀ a b : A, Hull A (a.val + a.val - b.val) → a = b

def EmptyHull (A : Set E) : Prop := ∀ x, Hull A x → x ∈ A

def Trapped (T : E → E) : Prop :=
  ∀ x, ∃ B : Finset E, ∀ n : ℕ, T^[n] x ∈ B

theorem weighted (w : List A) (x : E) :
    readBack w x + value w = (2:ℕ)^w.length • x := by sorry

theorem cycle_hull (w : List A) (hw : 0 < w.length) (x : E)
    (loopEq : readBack w x = x) : Hull A x := by sorry

theorem rigid_of_exposed
    (exposed : ∀ a : A, ∃ f : E →ₗ[ℤ] ℤ, ∀ b : A, b ≠ a → f a.val < f b.val) :
    Rigid A := by sorry

theorem empty_iff (r : Rule A T) (B : Finset E)
    (bound : ∀ x, Hull A x → x ∉ A → x ∈ B) :
    EmptyHull A ↔ Rigid A ∧
      ∀ w : List A, 0 < w.length → w.length ≤ B.card →
        ∀ x : E, readBack w x = x → ∀ a ∈ w, a.val = x := by sorry

theorem unique_code (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A) (x : E) :
    ∃! z : List A × A, Reduced z.1 z.2 ∧ readBack z.1 z.2.val = x := by sorry

theorem coding_iff (r : Rule A T) (trap : Trapped T) (rigid : Rigid A) :
    EmptyHull A ↔ ∀ x : E, ∃! z : List A × A, Reduced z.1 z.2 ∧ readBack z.1 z.2.val = x := by sorry

theorem trapped_lattice {I : Type} [Fintype I] {S : Set (I → ℤ)} {U : (I → ℤ) → I → ℤ}
    (r : Rule S U) (fin : S.Finite) : Trapped U := by sorry

variable {I : Type} {g : I → E →ₗ[ℤ] ℤ} {q : E} {f : E →ₗ[ℤ] ℤ}

def Win (g : I → E →ₗ[ℤ] ℤ) (x : E) := ∀ i, 0 < g i x

/-- Only tests on the digits are imposed on the inequalities. -/
def Seed (A : Set E) (q : E) (g : I → E →ₗ[ℤ] ℤ) :=
  q ∈ A ∧ Win g q ∧ (∀ a ∈ A, ∀ i, 0 ≤ g i a) ∧ ∀ a ∈ A, Win g a → a = q

def Top (A : Set E) (q : E) (f : E →ₗ[ℤ] ℤ) :=
  ∀ a ∈ A, a ≠ q → f a < f q

def FirstStep (A : Set E) (q : E) (g : I → E →ₗ[ℤ] ℤ) (x : E) :=
  Win g x ∧ x ≠ q ∧ ∃ a ∈ A, x = q + q - a

def Second (q : E) (g : I → E →ₗ[ℤ] ℤ) (f : E →ₗ[ℤ] ℤ) (x : E) :=
  Win g x ∧ x ≠ q ∧ ∀ y, Win g y → y ≠ q → f x ≤ f y

theorem win_code (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) {x : E} (win : Win g x) :
    ∃! w : List A, Reduced w (⟨q,seed.1⟩ : A) ∧ readBack w q = x := by sorry

theorem simultaneous (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) {x : E} (win : Win g x) :
    ∀ h : E →ₗ[ℤ] ℤ, (∀ a ∈ A, h a ≤ h q) → h q ≤ h x := by sorry

theorem reflection (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) (top : Top A q f) {x : E} (win : Win g x) (ne : x ≠ q) :
    ∃ y, FirstStep A q g y ∧ f q < f y ∧ f y ≤ f x ∧ (y ≠ x → f y < f x) := by sorry

theorem second_iff (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) (top : Top A q f) (x : E) :
    Second q g f x ↔ FirstStep A q g x ∧ ∀ y, FirstStep A q g y → f x ≤ f y := by sorry

theorem window (r : Rule A T) (trap : Trapped T) (empty : EmptyHull A)
    (seed : Seed A q g) (top : Top A q f) {δ : ℤ}
    (gap : ∀ y, FirstStep A q g y → δ ≤ f y - f q)
    (n : ℕ) {x : E} (win : Win g x) (budget : f x - f q < (2:ℤ)^n * δ) :
    T^[n] x = q ∧ ∃! w : List A, w.length = n ∧ readBack w q = x := by sorry

theorem sharp_window :
    ∃ (A : Set ℤ) (T : ℤ → ℤ) (g : Unit → ℤ →ₗ[ℤ] ℤ) (f : ℤ →ₗ[ℤ] ℤ),
      A.Finite ∧ Rule A T ∧ Trapped T ∧ EmptyHull A ∧ Seed A 1 g ∧ Top A 1 f ∧
      Second 1 g f 2 ∧ f 2 - f 1 = 1 ∧
      ∀ n : ℕ, ∃ x : ℤ, Win g x ∧ f x - f 1 = (2:ℤ)^n ∧ T^[n] x ≠ 1 := by sorry

end Graviterra.Basins

namespace Graviterra.GridApplication
open Graviterra.Ceiling Graviterra.Grids Graviterra.Basins Finset
open scoped Classical
variable {J : Type} [Fintype J]

theorem cube_rule (J : Type) [Fintype J] :
    ∃ T : Pt J → Pt J, Rule (D J) T ∧ Trapped T ∧ EmptyHull (D J) := by sorry

variable (a b c : ℤ)

def mass : Pt J →ₗ[ℤ] ℤ where
  toFun x := ∑ i, forward a b c x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' d x := by
    change ∑ i, (forward a b c (d • x)) i = d • ∑ i, (forward a b c x) i
    rw [map_smul,Finset.smul_sum]
    rfl

theorem mass_top (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Top (D J) (q J) (mass a b c) := by sorry

def Separates (g : Contact J → Pt J →ₗ[ℤ] ℤ) :=
  ∀ u, g u u.val = 0 ∧ ∀ z ∈ D J, z ≠ 0 → z ≠ u.val → 0 < g u z

theorem cube_seed (J : Type) [Fintype J] :
    (∃ g : Contact J → Pt J →ₗ[ℤ] ℤ, Separates g) ∧
    ∀ g : Contact J → Pt J →ₗ[ℤ] ℤ, Separates g → Seed (D J) (q J) g := by sorry

theorem cube_optimizer (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {g : Contact J → Pt J →ₗ[ℤ] ℤ} (sep : Separates g) :
    let f : Pt J →ₗ[ℤ] ℤ := mass a b c
    (∀ x, Win g x → x ≠ q J → f (q J) < f x) ∧
    (∀ x, Second (q J) g f x ↔ FirstStep (D J) (q J) g x ∧
      ∀ y, FirstStep (D J) (q J) g y → f x ≤ f y) ∧
    ∃ z, Second (q J) g f z ∧
      ∀ (n : ℕ) (x : Pt J), Win g x →
        f x - f (q J) < (2:ℤ)^n * (f z - f (q J)) →
        ∃! w : List (D J), w.length = n ∧ readBack w (q J) = x := by sorry

end Graviterra.GridApplication
end

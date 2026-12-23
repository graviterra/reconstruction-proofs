module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Graviterra · Sharp four-probe threshold and smooth classification

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Deficits are ordered by their four parity bits. The tangent is negated
so that its generators are nonnegative. Cost is coordinate sum.
-/

@[expose] public section
noncomputable section
namespace Replication.FiniteBudget
variable {I J : Type*} [Fintype J]
def cost (c : J → ℕ) := ∑ j, c j
def oddSet (c : J → ℕ) : Finset J := Finset.univ.filter fun j => c j % 2 = 1
end Replication.FiniteBudget

namespace Replication.Descent
variable {J K I : Type*} [Fintype J]
def value (c x : J → ℤ) : ℤ := ∑ j, c j * x j
def Covers (D : Set (J → ℤ)) : Prop :=
  ∀ x : J → ℤ, ∃ p ∈ D, ∀ j, x j % 2 = p j % 2
def Strict (g : I → J → ℤ) (x : J → ℤ) : Prop := ∀ i, 0 < value (g i) x
end Replication.Descent

namespace Replication.Fourteen
abbrev P := Fin 4 → ℤ
def row (a b c d : ℤ) : P := ![a,b,c,d]
def axis (j : Fin 4) : P := fun k => if k = j then 1 else 0
def ones : P := row 1 1 1 1
def len (x : P) := Replication.Descent.value ones x
end Replication.Fourteen

namespace Graviterra.Criterion
open Finset Replication.FiniteBudget
variable {I J : Type} [Fintype J]
def D (w : I → J → ℕ) (q : J → ℕ) : Set (J → ℕ) := {x | x = 0 ∨ x = q ∨ ∃ i, x = w i}
def counts (x : J → ℕ) : J → ℝ := fun j => x j
def ray (x : J → ℕ) : J → ℝ := (cost x : ℝ)⁻¹ • counts x
def others (w : I → J → ℕ) (q : J → ℕ) (i : I) : Set (J → ℝ) :=
  insert (ray q) ((fun k => ray (w k)) '' {j | i ≠ j})

def Geometric (N : ℕ) (w : I → J → ℕ) (q : J → ℕ) :=
  (∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) ∧ N < cost q ∧
  (∀ p : Finset J, ∃ x ∈ D w q, oddSet x = p) ∧
  (∀ x, counts x ∈ convexHull ℝ (counts '' D w q) → x ∈ D w q) ∧
  (∀ i, ray (w i) ∉ convexHull ℝ (others w q i))


end Graviterra.Criterion

namespace Graviterra.Models
open Replication.Fourteen (P row axis ones len)
open Replication.Descent
open Graviterra.Criterion (Geometric)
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

def code (x : P) : ℤ :=
  x 0 % 2 + 2 * (x 1 % 2) + 4 * (x 2 % 2) + 8 * (x 3 % 2)

/-- A Bézout certificate of primitivity in the integer lattice. -/
def Primitive (x : P) : Prop := ∃ a : P, value a x = 1

/-- All integral affine inequalities valid on the generating set. -/
def InHull (k : Fin 3) (x : P) : Prop :=
  ∀ a b, (∀ y ∈ D k, value a y ≤ b) → value a x ≤ b

/-- The cone of deficits, i.e. the negative of the tangent cone at q. -/
def Tangent (k : Fin 3) (x : Fin 4 → ℝ) : Prop :=
  ∃ f : Fin 16 → ℝ, (∀ i, 0 ≤ f i) ∧
    ∀ j, x j = ∑ i, f i * ((q j - digit k i j : ℤ) : ℝ)

def Extreme (k : Fin 3) (x : Fin 4 → ℝ) : Prop :=
  Tangent k x ∧ x ≠ 0 ∧ ∀ u v, Tangent k u → Tangent k v → u + v = x →
    ∃ c : ℝ, 0 ≤ c ∧ u = c • x

def gain : Fin 3 → Fin 14 → P :=
  ![![row 8 7 5 (-10),
    row 2 20 (-3) (-9),
    row 3 (-8) 6 0,
    row (-8) 0 14 (-8),
    row 0 (-7) 0 5,
    row (-3) 8 (-15) 9,
    row 1 9 (-16) 8,
    row (-1) (-3) (-4) 6,
    row 2 (-4) (-4) 6,
    row 3 (-2) 1 0,
    row (-10) 0 4 0,
    row (-2) (-10) 7 2,
    row 8 8 8 (-13),
    row (-10) 5 5 (-4)],
  ![row 8 7 5 (-10),
    row 1 17 3 (-12),
    row 3 (-8) 6 0,
    row (-8) 0 14 (-8),
    row 1 (-6) 0 4,
    row (-4) 5 (-9) 6,
    row 2 0 (-5) 4,
    row 0 (-2) (-4) 5,
    row 0 6 (-10) 5,
    row 4 (-4) 0 2,
    row (-10) 0 4 0,
    row (-2) (-10) 7 2,
    row 8 8 8 (-13),
    row (-10) 5 5 (-4)],
  ![row 8 7 5 (-10),
    row 2 13 9 (-15),
    row 3 (-8) 6 0,
    row (-8) 0 14 (-8),
    row 1 (-6) 0 4,
    row (-3) 1 (-3) 3,
    row (-1) 3 (-4) 2,
    row 2 (-2) (-8) 8,
    row 3 2 (-8) 5,
    row 6 (-4) (-4) 5,
    row (-10) 0 4 0,
    row (-2) (-10) 7 2,
    row 8 8 8 (-13),
    row (-10) 5 5 (-4)]]

def natPt (x : P) : Fin 4 → ℕ := fun j => (x j).toNat
def intPt (x : Fin 4 → ℕ) : P := fun j => x j
def w (k : Fin 3) (i : Fin 14) := natPt (contact k i)


theorem parity_slots (k : Fin 3) :
    code q = 15 ∧ code 0 = 0 ∧ (∀ i, code (deficit k i) = i.val + 1) ∧
    (∀ i, code (contact k i) = 14 - (i.val : ℤ)) := by
  sorry

theorem cover (k : Fin 3) : Covers (D k) := by
  sorry

theorem costs (k : Fin 3) :
    len q = 30 ∧ (∀ j, 0 < q j) ∧ ∀ i, (∀ j, 0 < contact k i j) ∧
      0 < len (contact k i) ∧ len (contact k i) ≤ 29 := by
  sorry

theorem empty_hull (k : Fin 3) (x : P) : InHull k x ↔ x ∈ D k := by
  sorry

theorem primitive (k : Fin 3) : Primitive q ∧
    ∀ i, Primitive (contact k i) ∧ Primitive (deficit k i) := by
  sorry

theorem exposure (k : Fin 3) :
    ∃ g : Fin 14 → P, (∀ i, value (g i) (contact k i) = 0) ∧
      (∀ i j, i ≠ j → 0 < value (g i) (contact k j)) ∧ Strict g q := by
  sorry

theorem minimum (k : Fin 3) (x : P) (h : Strict (gain k) x) : ∀ j, q j ≤ x j := by
  sorry

theorem realize (k : Fin 3) : ∃ g : Fin 14 → P,
    (∃ root : Fin 4 → ℕ, ∃ rivals : Fin 14 → Fin 4 → ℕ,
      ∀ i j, g i j = (root j : ℤ) - rivals i j) ∧
    Strict g q ∧ (∀ i, value (g i) (contact k i) < 0 ∧
      ∀ j, j ≠ i → 0 < value (g j) (contact k i)) ∧
    (∀ x, 0 < len x → len x ≤ 30 →
      (∀ i, value (g i) x ≠ 0) ∧ Function.Injective (fun i => value (g i) x) ∧
      ((∀ i, 0 ≤ value (g i) x) ↔ x = q)) := by
  sorry

theorem orthant (k : Fin 3) (x : Fin 4 → ℝ) : Tangent k x ↔ ∀ j, 0 ≤ x j := by
  sorry

theorem rays (k : Fin 3) (x : Fin 4 → ℝ) : Extreme k x ↔
    ∃ i : Fin 4, ∃ a : ℝ, 0 < a ∧ ∀ j, x j = if j = i then a else 0 := by
  sorry

theorem at_top (k : Fin 3) (x : P) (hx : x ∈ D k) :
    Extreme k (fun j => ((q j - x j : ℤ) : ℝ)) ↔ ∃ i, x = q - axis i := by
  sorry

theorem basis_expansion (v : P) :
    ∃! c : Fin 4 → ℤ, v = ∑ i, c i • axis i := by
  sorry

theorem rigidity {k l : Fin 3} (F : P →ₗ[ℤ] P) (cost : ∀ x, len (F x) = len x)
    (inc : ∀ x ∈ D k, F x ∈ D l) : k = l ∧ ∀ x, F x = x := by
  sorry

theorem inequivalent (k l : Fin 3) :
    (∃ F : P ≃ₗ[ℤ] P, (∀ x, len (F x) = len x) ∧ F '' D k = D l) ↔ k = l := by
  sorry

theorem geometric (k : Fin 3) : Geometric 29 (w k) (natPt q) := by
  sorry

end Graviterra.Models

namespace Graviterra.Smooth
open Finset
structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def wt (x : Q) := x.a+x.b+x.c+x.d
def plus (x y : Q) : Q := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def times (n : ℕ) (x : Q) : Q := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def divisor (x : Q) := (x.a.gcd x.b).gcd (x.c.gcd x.d)
def zero : Q := ⟨0,0,0,0⟩
def code (x : Q) := x.a%2 + 2*(x.b%2) + 4*(x.c%2) + 8*(x.d%2)
def Below (x y : Q) := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d
def Pos (x : Q) := 0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d
def anchors (q : Q) : List Q :=
  [⟨q.a-1,q.b,q.c,q.d⟩, ⟨q.a,q.b-1,q.c,q.d⟩,
   ⟨q.a,q.b,q.c-1,q.d⟩, ⟨q.a,q.b,q.c,q.d-1⟩]
def cost (w x : Q) := w.a*x.a + w.b*x.b + w.c*x.c + w.d*x.d
def Linear (f : Q → ℝ) := ∀ x y, f (plus x y) = f x + f y
def Inside (D : Finset Q) (x : Q) := ∀ f : Q → ℝ, Linear f →
  ∀ b, (∀ y ∈ D, b ≤ f y) → b ≤ f x

/-- In the lattice basis given by the negatives of the four primitive edge
directions, the four anchors occur and every point is below the top. -/
structure Frame (N : ℕ) (w q : Q) (U : Finset Q) : Prop where
  ordered : q.a ≤ q.b ∧ q.b ≤ q.c ∧ q.c ≤ q.d
  positive : Pos q
  prices : Pos w
  top : N < cost w q
  light : ∀ x ∈ U, 0 < cost w x ∧ cost w x ≤ N
  size : U.card = 14
  box : ∀ x ∈ U, Below x q
  axes : ∀ x ∈ anchors q, x ∈ U
  parity : ∀ i < 16, ∃ x ∈ insert zero (insert q U), code x = i
  empty : ∀ x, Inside (insert zero (insert q U)) x → x ∈ insert zero (insert q U)
  exposed : ∃ g : Q → Q → ℝ, ∀ v ∈ U, Linear (g v) ∧ g v v = 0 ∧
    0 < g v q ∧ ∀ u ∈ U, u ≠ v → 0 < g v u


def top : Q := ⟨3,7,9,11⟩
def row0 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,6,8,9⟩,
   ⟨3,7,9,10⟩,
   ⟨2,7,9,10⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]
def row1 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,6,8,9⟩,
   ⟨3,7,9,10⟩,
   ⟨2,5,7,8⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]
def row2 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,4,6,7⟩,
   ⟨3,7,9,10⟩,
   ⟨2,5,7,8⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]


open Replication.Descent (value)
open Replication.Fourteen (P row)

def lattice (x : Q) : P := row x.a x.b x.c x.d
def table (k : Fin 3) := if k.val = 0 then row0.toFinset else if k.val = 1 then row1.toFinset else row2.toFinset
def unit : Q := ⟨1,1,1,1⟩

theorem lower {N : ℕ} {w q : Q} {U : Finset Q} (h : Frame N w q U) :
    29 ≤ N ∧ (N ≤ 29 → N = 29 ∧ w = unit ∧ q = top ∧ ∃ k, U = table k) := by
  sorry

theorem identify (k : Fin 3) (x : Q) :
    x ∈ table k ↔ ∃ i, lattice x = Models.contact k i := by
  sorry

theorem frame (k : Fin 3) : Frame 29 unit top (table k) := by
  sorry

theorem sharp {N : ℕ} (w q : Q) (U : Finset Q) (capN : N ≤ 29) :
    Frame N w q U ↔ N = 29 ∧ w = unit ∧ q = top ∧ ∃! k, U = table k := by
  sorry

end Graviterra.Smooth

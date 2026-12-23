module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Graviterra · Simple tops and the three contact tables in the original lattice.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
@[expose] public section
noncomputable section
namespace Graviterra.Height
open Finset
open scoped BigOperators
abbrev Point := Fin 4 → ℝ
end Graviterra.Height
namespace Graviterra.FirstWin
abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
end Graviterra.FirstWin

open Matrix
namespace Graviterra.EdgeIndex
open Graviterra.FirstWin Graviterra.Height

abbrev IntRow (n : ℕ) := Fin n → ℤ
abbrev Edge := Matrix (Fin 4) (Fin 4) ℤ

def edge (A : Edge) : Sq 4 := A.map (Int.castRingHom ℝ)
end Graviterra.EdgeIndex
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
namespace Graviterra.Smooth
open Finset
structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq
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


def table (k : Fin 3) := if k.val = 0 then row0.toFinset else if k.val = 1 then row1.toFinset else row2.toFinset
def unit : Q := ⟨1,1,1,1⟩
end Graviterra.Smooth
end


@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Replication.FiniteBudget
open Replication.Fourteen (P axis row)
open scoped Classical

abbrev Counts := Fin 4 → ℕ
abbrev Family := Fin 14 → Counts
def embed (x : Counts) : P := fun i => x i


end Graviterra.Normal
end

@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Graviterra.Smooth
open Replication.Fourteen (P axis row)
open scoped Classical

def asQ (x : P) : Q := ⟨(x 0).toNat,(x 1).toNat,(x 2).toNat,(x 3).toNat⟩
def lattice (z : Q) : P := row z.a z.b z.c z.d
def point (E : P ≃+ P) (x : Counts) : Q := asQ (E (embed x))
def contacts (E : P ≃+ P) (w : Family) : Finset Q := univ.image (fun i => point E (w i))
def amount : P →+ ℤ where
  toFun z := ∑ j, z j
  map_zero' := by simp
  map_add' := by intros; simp [sum_add_distrib]
end Graviterra.Normal
end

@[expose] public section
noncomputable section
namespace Graviterra.Adapter
open Finset Matrix Graviterra.EdgeIndex Graviterra.Height Graviterra.Criterion
open scoped Classical

def TopEdge (w : Fin 14 → Fin 4 → ℕ) (q p : Fin 4 → ℕ) :=
  p ∈ D w q ∧ p ≠ q ∧ ∃ f : Point →ₗ[ℝ] ℝ, f (counts p) = f (counts q) ∧
    ∀ x ∈ D w q, x ≠ p → x ≠ q → f (counts q) < f (counts x)
open Graviterra.Criterion Graviterra.Normal Graviterra.Smooth Graviterra.EdgeIndex
open Replication.Fourteen (P)
variable {A : Edge} {N : ℕ} {w : Family} {q : Counts}

/-- The columns of A are precisely the displacements along the incident edges,
towards the top. A priori the zero digit is allowed as another endpoint. -/
structure Incident (w : Family) (q : Counts) (A : Edge) : Prop where
  forward : ∀ p, TopEdge w q p → ∃ j, counts q - counts p = (edge A).col j
  backward : ∀ j, ∃ p, TopEdge w q p ∧ counts q - counts p = (edge A).col j

theorem no_origin {N : ℕ} {w : Fin 14 → Fin 4 → ℕ} {q : Fin 4 → ℕ} (r : Geometric N w q) : ¬ TopEdge w q 0 := by sorry

theorem simple_gap (r : Geometric N w q) (e : Incident w q A) (reg : A.det ≠ 0)
    (bound : N ≤ 29) : A.det.natAbs = 1 ∨ 7 ≤ A.det.natAbs ∧ A.det.natAbs ≤ 1806 := by sorry

theorem simple_alternative (r : Geometric N w q) (e : Incident w q A) (reg : A.det ≠ 0)
    (bound : N ≤ 29) :
    (A.det.natAbs = 1 ∧ N = 29 ∧ Replication.FiniteBudget.cost q = 30 ∧
      ∃ B : P ≃+ P, (∀ z, amount (B z) = amount z) ∧
        B (embed q) = lattice top ∧
        (∀ x ∈ D w q, lattice (point B x) = B (embed x)) ∧
        ∃! k : Fin 3, contacts B w = table k) ∨
    (7 ≤ A.det.natAbs ∧ A.det.natAbs ≤ 1806) := by sorry

end Graviterra.Adapter

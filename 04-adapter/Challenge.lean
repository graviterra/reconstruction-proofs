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

/-! Graviterra · Transport from the original lattice to simple top coordinates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
@[expose] public section
noncomputable section
namespace Graviterra.Height
open Finset
open scoped BigOperators
abbrev Point := Fin 4 → ℝ
def ht (x : Point) : ℝ := ∑ i, x i
def Box (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i < 1
def Integral (x : Point) : Prop := ∃ k : ℤ, ht x = k
/-- P lists all residue classes in the half-open unit cube. -/
def AllClasses (L : AddSubgroup Point) (P : Finset Point) :=
  ∀ x, x ∈ P ↔ x ∈ L ∧ Box x

open scoped Classical
def unit (i : Fin 4) : Point := fun j => if j = i then 1 else 0
def vertices (C : Finset Point) (q : Point) : Finset Point := insert 0 (insert q C)
def Hull (A : Finset Point) (x : Point) :=
  ∀ f : Point →ₗ[ℝ] ℝ, ∀ b : ℝ, (∀ v ∈ A, b ≤ f v) → b ≤ f x

/-- Simple top in primitive edge coordinates. The four anchors and upper
orthant inequalities are the coordinate data of the four top edges.
Hull means the intersection of all closed supporting half-spaces. -/
structure Geometry (L : AddSubgroup Point) (P H C : Finset Point) (q : Point)
    (g : Point → Point →ₗ[ℝ] ℝ) : Prop where
  integers : ∀ v : Fin 4 → ℤ, (fun i => (v i : ℝ)) ∈ L
  all : AllClasses L P
  classes : ∀ u, u ∈ H ↔ u ∈ L ∧ Box u ∧ Integral u
  lattice : ∀ x ∈ vertices C q, x ∈ L
  upper : ∀ x ∈ vertices C q, ∀ i, x i ≤ q i
  axes : ∀ i, q - unit i ∈ C
  parity : ∀ x ∈ L, ∃ p ∈ vertices C q, ∃ y ∈ L, y + y = x + p
  empty : ∀ x ∈ L, Hull (vertices C q) x → x ∈ vertices C q
  exposed : ∀ v ∈ C, g v v = 0 ∧ 0 < g v q ∧ ∀ w ∈ C, w ≠ v → 0 < g v w


end Graviterra.Height

namespace Graviterra.FirstWin
abbrev grid (n : ℕ) := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup
abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
end Graviterra.FirstWin

open Matrix Set
namespace Graviterra.EdgeIndex
open Graviterra.FirstWin Graviterra.Height

abbrev IntRow (n : ℕ) := Fin n → ℤ
abbrev Edge := Matrix (Fin 4) (Fin 4) ℤ

def edge (A : Edge) : Sq 4 := A.map (Int.castRingHom ℝ)

/-- All original lattice points, expressed in the real edge coordinates. -/
def pregrid (A : Edge) : AddSubgroup Point :=
  (grid 4).comap (edge A).mulVecLin.toAddMonoidHom

end Graviterra.EdgeIndex
namespace Replication.FiniteBudget
variable {I J : Type*} [Fintype J]
def cost (c : J → ℕ) := ∑ j, c j
def oddSet (c : J → ℕ) : Finset J := Finset.univ.filter fun j => c j % 2 = 1
end Replication.FiniteBudget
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
namespace Graviterra.Adapter
open Finset Matrix Graviterra.EdgeIndex Graviterra.Height Graviterra.Criterion
open scoped Classical

def TopEdge (w : Fin 14 → Fin 4 → ℕ) (q p : Fin 4 → ℕ) :=
  p ∈ D w q ∧ p ≠ q ∧ ∃ f : Point →ₗ[ℝ] ℝ, f (counts p) = f (counts q) ∧
    ∀ x ∈ D w q, x ≠ p → x ≠ q → f (counts q) < f (counts x)

/-- The columns give exactly the displacements from the adjacent contacts
to the top, with no condition on the rest of the digit set. -/
structure Steps (w : Fin 14 → Fin 4 → ℕ) (q : Fin 4 → ℕ) (A : Edge) : Prop where
  forward : ∀ p, TopEdge w q p → ∃ j, counts q - counts p = (edge A).col j
  backward : ∀ j, ∃ i, TopEdge w q (w i) ∧ counts q - counts (w i) = (edge A).col j

variable {A : Edge} {N : ℕ} {w : Fin 14 → Fin 4 → ℕ} {q : Fin 4 → ℕ}
theorem support_of_edges (r : Geometric N w q) (reg : A.det ≠ 0) (e : Steps w q A) :
    (∀ j, ∃ i, counts q - counts (w i) = (edge A).col j) ∧
    (∀ x ∈ D w q, ∃ t : Point, 0 ≤ t ∧ edge A *ᵥ t = counts q - counts x) := by
  sorry
theorem adapt_edges (r : Geometric N w q) (reg : A.det ≠ 0) (costBound : N ≤ 29)
    (e : Steps w q A) :
    ∃ P H C q' g, Geometry (pregrid A) P H C q' g ∧ (∀ j, 0 < ∑ i, A i j) ∧
      (∀ x ∈ C, ∑ i, (edge A *ᵥ x) i ≤ 29) := by
  sorry
end Graviterra.Adapter

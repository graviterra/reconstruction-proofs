module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Graviterra · Simple-top determinant index in the original lattice.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
@[expose] public section
noncomputable section
namespace Graviterra.Height
open Finset
open scoped BigOperators
abbrev Point := Fin 4 → ℝ
def ht (x : Point) : ℝ := ∑ i, x i
def Box (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i < 1
def part (x : Point) : Point := fun i => Int.fract (x i)
def Integral (x : Point) : Prop := ∃ k : ℤ, ht x = k
def m (q : Point) := ht q - 1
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


def Affordable (C : Finset Point) (w : Point) (N : ℕ) :=
  (∀ i, 1 ≤ w i) ∧ ∀ x ∈ C, ∑ i, w i * x i ≤ N

end Graviterra.Height

namespace Graviterra.FirstWin
abbrev grid (n : ℕ) := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup
abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def pole (n : ℕ) : Row (n+1) := Pi.single 0 1
end Graviterra.FirstWin

open Matrix Set
namespace Graviterra.EdgeIndex
open Graviterra.FirstWin Graviterra.Height

abbrev IntRow (n : ℕ) := Fin n → ℤ
abbrev Edge := Matrix (Fin 4) (Fin 4) ℤ

def asReal {n : ℕ} (v : IntRow n) : Row n := fun i => (v i : ℝ)
def edge (A : Edge) : Sq 4 := A.map (Int.castRingHom ℝ)

/-- All original lattice points, expressed in the real edge coordinates. -/
def pregrid (A : Edge) : AddSubgroup Point :=
  (grid 4).comap (edge A).mulVecLin.toAddMonoidHom

variable {A : Edge} {P H C : Finset Point} {q : Point} {g : Point → Point →ₗ[ℝ] ℝ}


theorem card_cosets (h : A.det ≠ 0) :
    Nat.card (IntRow 4 ⧸ A.mulVecLin.range) = A.det.natAbs := by
  sorry

theorem class_iff (h : A.det ≠ 0) {x y : Point} {u v : IntRow 4}
    (hx : asReal u = edge A *ᵥ x) (hy : asReal v = edge A *ᵥ y) :
    (Submodule.Quotient.mk u : IntRow 4 ⧸ A.mulVecLin.range) = Submodule.Quotient.mk v ↔
      part x = part y := by
  sorry

theorem residue_equiv (h : A.det ≠ 0) (classes : AllClasses (pregrid A) P) :
    Nonempty (↥P ≃ (IntRow 4 ⧸ A.mulVecLin.range)) := by
  sorry

theorem residue_card (h : A.det ≠ 0) (classes : AllClasses (pregrid A) P) :
    P.card = A.det.natAbs := by
  sorry

theorem simple_determinant (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0)
    (top : edge A *ᵥ q = pole 3) :
    (P.card : ℝ) * (∏ i, q i) < 2 * (ht q - 1)^3 := by
  sorry

theorem simple_cap (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0)
    (top : edge A *ᵥ q = pole 3) {w : Point} {N : ℕ}
    (cost : Affordable C w N) (budget : N ≤ 29) :
    P.card = A.det.natAbs ∧ A.det.natAbs ≤ 1806 ∧ (H.card:ℝ) < m q ∧ m q ≤ N := by
  sorry

theorem top_first (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0) :
    ∃ B : Edge, B.det = A.det ∧ pregrid B = pregrid A ∧ edge B *ᵥ q = pole 3 := by
  sorry

theorem index_obstruction (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0) :
    (P.card : ℝ) * (∏ i, q i) < 2 * (ht q - 1)^3 := by
  sorry

theorem index_bound (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0)
    {w : Point} {N : ℕ} (cost : Affordable C w N) (budget : N ≤ 29) :
    P.card = A.det.natAbs ∧ A.det.natAbs ≤ 1806 ∧ (H.card:ℝ) < m q ∧ m q ≤ N := by
  sorry

end Graviterra.EdgeIndex


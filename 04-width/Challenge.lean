module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.BigOperators.Pi
@[expose] public section
/-! Graviterra · The geometry of minimal premises at the parity ceiling.
Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Finset
open scoped Classical
namespace Replication.FiniteBudget
variable {I J : Type*} [Fintype J] {N : ℕ}
def cost (c : J → ℕ) := ∑ j, c j
def Word (J : Type*) [Fintype J] (N : ℕ) :=
  { c : J → ℕ // 0 < cost c ∧ cost c ≤ N }
def total (v : J → ℝ) (c : J → ℕ) : ℝ := ∑ j, (c j : ℝ) * v j
def oddSet (c : J → ℕ) : Finset J := univ.filter fun j => c j % 2 = 1
end Replication.FiniteBudget
namespace Graviterra.Criterion
open Replication.FiniteBudget
variable {I J : Type} [Fintype J]

def D (w : I → J → ℕ) (q : J → ℕ) : Set (J → ℕ) := {x | x = 0 ∨ x = q ∨ ∃ i, x = w i}

def Hull (A : Set (J → ℕ)) (x : J → ℕ) :=
  ∀ f : J → ℝ, ∀ b : ℝ, (∀ y ∈ A, b ≤ total f y) → b ≤ total f x

def Config (N : ℕ) (w : I → J → ℕ) (q : J → ℕ) :=
  (∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) ∧ N < cost q ∧
  (∀ p : Finset J, ∃ x ∈ D w q, oddSet x = p) ∧
  (∀ x, Hull (D w q) x → x ∈ D w q) ∧
  (∃ g : I → J → ℝ, (∀ i, total (g i) (w i) = 0) ∧
    (∀ i j, i ≠ j → 0 < total (g i) (w j)) ∧ (∀ i, 0 < total (g i) q))

def Critical (N : ℕ) (v : I → J → ℝ) :=
  (∀ x, 0 < cost x → cost x ≤ N → ¬ ∀ i, 0 < total (v i) x) ∧
  (∀ i, ∃ x, 0 < cost x ∧ cost x ≤ N ∧ ∀ j, j ≠ i → 0 < total (v j) x)

def ExitBy (R : ℕ) (v : I → J → ℝ) :=
  ∃ x, 0 < cost x ∧ cost x ≤ R ∧ ∀ i, 0 < total (v i) x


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
namespace Graviterra.Uniform
open Replication.FiniteBudget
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

namespace Graviterra.Frontier
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion
variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}
variable {w : I → D → ℕ} {q : D → ℕ}
def TwoLevels {D : Type} [Fintype D] (A : Set (D → ℕ)) :=
  ∃ h : D → ℤ, h ≠ 0 ∧ ∀ x ∈ A, total (fun j => (h j:ℝ)) x = 0 ∨ total (fun j => (h j:ℝ)) x = 1

def AllVertices {D : Type} [Fintype D] (A : Set (D → ℕ)) :=
  ∀ x ∈ A, ∃ f : D → ℝ, ∀ y ∈ A, y ≠ x → total f x < total f y

def WidthThree :=
  ∀ (D : Type) [Fintype D], Fintype.card D = 3 → ∀ A : Set (D → ℕ),
    A.Finite → 0 ∈ A → AllVertices A →
    (∀ x, counts x ∈ convexHull ℝ (counts '' A) → x ∈ A) → TwoLevels A

theorem no_width (d : Fintype.card D = 3) (n : Fintype.card I = 6) (cfg : Config N w q) :
    ¬ TwoLevels (Graviterra.Criterion.D w q) := by
  sorry

theorem vertices (cfg : Config N w q) : AllVertices (Graviterra.Criterion.D w q) := by
  sorry

theorem three_upper (width : WidthThree) (N : ℕ) :
    Graviterra.Uniform.H 3 N ≤ 5 := by
  sorry

end Graviterra.Frontier

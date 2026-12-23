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

theorem noEarlier {N : ℕ} {w : I → J → ℕ} {q : J → ℕ} {g : I → J → ℝ}
    (budget : ∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) (later : N < cost q)
    (parity : ∀ p : Finset J, ∃ x ∈ D w q, oddSet x = p)
    (hull : ∀ x, Hull (D w q) x → x ∈ D w q)
    (zero : ∀ i, total (g i) (w i) = 0)
    (positive : ∀ i j, i ≠ j → 0 < total (g i) (w j))
    (exit : ∀ i, 0 < total (g i) q) :
    ∀ x, 0 < cost x → cost x < cost q → ¬ ∀ i, 0 < total (g i) x := by
  sorry

theorem reverse {N : ℕ} {w : I → J → ℕ} {q : J → ℕ} (h : Config N w q) :
    ∃ v : I → J → ℝ, Critical N v ∧ ExitBy (cost q) v := by
  sorry

theorem hull_iff {A : Set (J → ℕ)} (h : A.Finite) (x : J → ℕ) :
    Hull A x ↔ counts x ∈ convexHull ℝ (counts '' A) := by
  sorry

end Graviterra.Criterion
namespace Graviterra.Criterion
open Replication.FiniteBudget
variable {I J : Type} [Fintype I] [Fintype J] {N : ℕ} {w : I → J → ℕ} {q : J → ℕ}
theorem primal_iff : Config N w q ↔ Geometric N w q := by
  sorry

variable [Nontrivial I]
theorem forward (size : Fintype.card I + 2 = 2 ^ Fintype.card J)
    {v : I → J → ℝ} (h : Critical N v) :
    ∃ w : I → J → ℕ, ∃ q, Config N w q ∧ cost q ≤ N + N ∧
      ∀ R, ExitBy R v → cost q ≤ R := by
  sorry

theorem characterization (N : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v) ↔ (∃ w : I → J → ℕ, ∃ q, Geometric N w q) := by
  sorry

theorem deadline (N R : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v ∧ ExitBy R v) ↔
    (∃ w : I → J → ℕ, ∃ q, Geometric N w q ∧ cost q ≤ R) := by
  sorry

theorem next_cost (N : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v ∧ ExitBy (N+1) v) ↔
    (∃ w : I → J → ℕ, ∃ q, Geometric N w q ∧ cost q = N+1) := by
  sorry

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
def GeometryAt (d N : ℕ) (next : Bool) :=
  ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (w : I → D → ℕ) (q : D → ℕ),
    Fintype.card D = d ∧ Fintype.card I + 2 = 2^d ∧ Geometric N w q ∧
    (next = true → cost q = N+1)

theorem premise_iff (v : I → D → ℝ) : Premise N v ↔ Critical N v := by
  sorry

theorem strict_exit {v : I → D → ℝ} (h : Critical N v) (ex : ExitBy (N+1) v) :
    ∃ u : I → D → ℝ, Exits N u := by
  sorry

theorem upper_limit {d : ℕ} (dim : 2 ≤ d) (N : ℕ) :
    J d N ≤ H d N ∧ H d N ≤ 2^d-2 := by
  sorry

theorem H_iff (d N : ℕ) (dim : 2 ≤ d) : H d N = 2^d-2 ↔ GeometryAt d N false := by
  sorry

theorem J_iff (d N : ℕ) (dim : 2 ≤ d) : J d N = 2^d-2 ↔ GeometryAt d N true := by
  sorry

theorem every_rank_one (d N : ℕ) (dim : 4 ≤ d) (time : 9*d+20 ≤ N) :
    J d N = 2^d-2 ∧ H d N = 2^d-2 := by
  sorry

theorem all_offsets (d a b c : ℕ) (dim : 5 ≤ d) :
    let N := 9*d + 11 + 11*a + 7*b + 3*c
    J d N = 2^d-2 ∧ H d N = 2^d-2 := by
  sorry

theorem all_four (a b c : ℕ) :
    let N := 29 + 11*a + 7*b + 3*c
    J 4 N = 14 ∧ H 4 N = 14 := by
  sorry

theorem three_lower (N : ℕ) (time : 3 ≤ N) : 5 ≤ J 3 N ∧ 5 ≤ H 3 N := by
  sorry

theorem two (N : ℕ) (time : 0 < N) : J 2 N = 2 ∧ H 2 N = 2 := by
  sorry

end Graviterra.Frontier

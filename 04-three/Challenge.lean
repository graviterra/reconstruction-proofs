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
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section
/-! Graviterra · Three probes without a lattice-width assumption.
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
open Graviterra.Criterion
variable {I D : Type}

def SectorCircuit (w : I → D → ℕ) : Prop :=
  ∀ {r s x y : I}, [r,s,x,y].Nodup → ∀ {p q a b : ℕ},
    0 < p → 0 < q → 0 < a → 0 < b →
    (p:ℝ) • counts (w r) + (q:ℝ) • counts (w s) =
      (a:ℝ) • counts (w x) + (b:ℝ) • counts (w y) →
    (p+q = a+b → p=q ∧ p=a ∧ p=b) ∧
    (a+b < p+q →
      min p q ∣ p ∧ min p q ∣ q ∧ min p q ∣ a ∧ min p q ∣ b ∧
      min p q = min a (min b (p+q-(a+b))) ∧ max a b < max p q ∧
      Nat.Coprime (max p q / min p q) (a / min p q) ∧
      Nat.Coprime (max p q / min p q) (b / min p q))

structure SectorLaw (w : I → D → ℕ) : Prop where
  expose : ∀ r : I, ∃ f : (D → ℝ) →ₗ[ℝ] ℝ, f (counts (w r)) = 0 ∧
    ∀ i, r ≠ i → 0 < f (counts (w i))
  circuit : SectorCircuit w

structure SectorRow (w : I → D → ℕ) (R X Y Z : I) where
  P : ℕ
  b : ℕ
  c : ℕ
  posP : 0 < P
  posb : 0 < b
  posc : 0 < c
  ble : b ≤ P
  cle : c ≤ P
  sumle : b+c ≤ P+1
  unit : b = 1 ∨ c = 1 ∨ b+c=P
  gcdB : P.Coprime b
  gcdC : P.Coprime c
  eq : (P:ℝ) • counts (w R) + counts (w X) =
    (b:ℝ) • counts (w Y) + (c:ℝ) • counts (w Z)

def Placed (w : I → D → ℕ) (R X Y Z : I) : Prop :=
  Nonempty (SectorRow w R X Y Z) ∨ Nonempty (SectorRow w R Y X Z) ∨
    Nonempty (SectorRow w R Z X Y)

end Graviterra.Frontier
namespace Graviterra.Circuit
def EmptyHull {D I : Type} (w : I → D → ℕ) : Prop :=
  ∀ {K : Type} [Fintype K] (z : K → D → ℕ), Function.Injective z →
    (∀ i, z i = 0 ∨ ∃ t, z i = w t) → ∀ u : K → ℝ, (∀ i, 0 ≤ u i) →
    (∀ i, u i < 1) → (∑ i, u i) = 1 →
    (∀ j, ∃ n : ℤ, ∑ i, u i * (z i j : ℝ) = (n:ℝ)) → False

end Graviterra.Circuit
namespace Graviterra.Circuit
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion Graviterra.Circuit
theorem covariance {I : Type} [Fintype I] (c : I → ℤ) (nz : ∀ i, c i ≠ 0)
    (zero : ∑ i, c i = 0) (cop : ∀ i j, i ≠ j → Nat.Coprime (c i).natAbs (c j).natAbs)
    (C : ℝ) (sq : ∀ x : ℝ, (∀ i, Int.fract ((c i : ℝ) * x) ≠ 0) →
      4 * ((∑ i, Int.fract ((c i : ℝ) * x)) - (Fintype.card I : ℝ) / 2)^2 = C) :
    3 * C = (Fintype.card I : ℝ) + (∑ i, 1 / (c i : ℝ))^2 - ∑ i, 1 / (c i : ℝ)^2 := by
  sorry

end Graviterra.Circuit
namespace Graviterra.Frontier
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion Graviterra.Circuit
variable {I D : Type} [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
theorem contact_empty [Fintype I] (cfg : Config N w q)
    {J : Type} [Fintype J] (z : J → D → ℕ)
    (inj : Function.Injective z) (inc : ∀ i, z i = 0 ∨ ∃ t, z i = w t)
    (u : J → ℝ) (nn : ∀ i, 0 ≤ u i) (lt : ∀ i, u i < 1)
    (one : ∑ i, u i = 1) (lat : ∀ j, ∃ n : ℤ, ∑ i, u i * (z i j : ℝ) = (n:ℝ)) :
    False := by
  sorry

end Graviterra.Frontier
namespace Graviterra.Frontier
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion Graviterra.Circuit
theorem sector_circuit {I D : Type} {w : I → D → ℕ}
    (empty : EmptyHull w) (inj : Function.Injective w) (nz : ∀ i, w i ≠ 0) : SectorCircuit w := by
  sorry

end Graviterra.Frontier
namespace Graviterra.Frontier
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion Graviterra.Circuit
variable {I D : Type} [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
theorem six_placed [Fintype I] (law : SectorLaw w) (card : Fintype.card I = 6)
    (dim : Fintype.card D = 3) :
    ∃ X Y Z R S T : I, [X,Y,Z,R,S,T].Nodup ∧
      Placed w R X Y Z ∧ Placed w S X Y Z ∧ Placed w T X Y Z := by
  sorry

end Graviterra.Frontier
namespace Graviterra.Frontier
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion Graviterra.Circuit
variable {I D : Type} {w : I → D → ℕ}
theorem sectors (law : SectorLaw w) (X Y Z R S T : I) (dis : [X,Y,Z,R,S,T].Nodup)
    (r : Placed w R X Y Z) (s : Placed w S X Y Z) (t : Placed w T X Y Z) : False := by
  sorry

end Graviterra.Frontier
namespace Graviterra.Frontier
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion Graviterra.Circuit
variable {I D : Type} [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
theorem contact_law [Fintype I] (cfg : Config N w q) : SectorLaw w := by
  sorry

theorem no_six [Fintype I] (d : Fintype.card D = 3)
    (n : Fintype.card I = 6) (cfg : Config N w q) : False := by
  sorry

theorem direct_bound (N : ℕ) : H 3 N ≤ 5 := by
  sorry

theorem three_exact (N : ℕ) (time : 0 < N) :
    J 3 N = H 3 N ∧ H 3 N = min (N + 2) 5 := by
  sorry

theorem three_constant :
    IsGreatest {m | ∃ N : ℕ, 0 < N ∧ H 3 N = m} 5 := by
  sorry

end Graviterra.Frontier
end

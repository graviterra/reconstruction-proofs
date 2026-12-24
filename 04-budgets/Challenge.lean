module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Graviterra · Least budgets and intrinsic decoding. -/
@[expose] public section
noncomputable section
namespace Replication.FiniteBudget
open Finset
variable {I J : Type*} [Fintype J] {N : ℕ}

def cost (c : J → ℕ) := ∑ j, c j

def Word (J : Type*) [Fintype J] (N : ℕ) :=
  { c : J → ℕ // 0 < cost c ∧ cost c ≤ N }

instance wordFintype : Fintype (Word J N) := by
  classical
  let f : Word J N → (J → Fin (N+1)) := fun w j =>
    ⟨w.val j, Nat.lt_succ_of_le ((single_le_sum (f := w.val)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans w.property.2)⟩
  refine Fintype.ofInjective f ?_
  intro w u he
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun he j)

end Replication.FiniteBudget

namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def high (A : I → D → ℝ) (i : I) (p : D → ℕ) :=
  ∀ k, k ≠ i → eval (A k) p < eval (A i) p
def covers (H : (D → ℕ) → ℝ) (E : Set (D → ℕ)) (B : Finset (D → ℝ)) :=
  (∀ x ∈ B, ∀ w ∈ E, eval x w ≤ H w) ∧ (∀ w ∈ E, ∃ x ∈ B, eval x w = H w)

def strictAt (A : Finset (D → ℝ)) (a : D → ℝ) (w : D → ℕ) :=
  ∀ x ∈ A, x ≠ a → eval x w < eval a w

end Graviterra.Capacity

namespace Graviterra.Facets
open Finset
open Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 900000

open Filter
def P (H : (D → ℕ) → ℝ) : Set (D → ℝ) :=
  {x | ∀ w, eval x w ≤ H w}
def Cut (H : (D → ℕ) → ℝ) (p : D → ℕ) : Set (D → ℝ) :=
  {x | x ∈ P H ∧ eval x p = H p}
def along (x y : D → ℝ) (t : ℝ) := fun j => t*x j + (1-t)*y j

def ProperFace (H : (D → ℕ) → ℝ) (S : Set (D → ℝ)) :=
  S.Nonempty ∧ S ⊂ P H ∧ ∀ x ∈ P H, ∀ y ∈ P H, ∀ t : ℝ, 0 < t → t < 1 →
    (along x y t ∈ S ↔ x ∈ S ∧ y ∈ S)
def Facet (H : (D → ℕ) → ℝ) (S : Set (D → ℝ)) :=
  ProperFace H S ∧ ∀ T, ProperFace H T → S ⊆ T → S = T

def Determines (H : (D → ℕ) → ℝ) (m : ℕ) (E : Finset (D → ℕ)) :=
  ∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B

end Graviterra.Facets

namespace Graviterra.Ties
open Finset Module Capacity
variable {D : Type} [Fintype D]

def vector (p : D → ℕ) (j : D) := (p j : ℝ)

def dim (U : Set (D → ℕ)) : ℕ := finrank ℝ (Submodule.span ℝ (vector '' U))

end Graviterra.Ties

namespace Graviterra.Budgets
open Finset Module Capacity Ties Filter Replication.FiniteBudget
open scoped Classical

variable {D I J : Type} [Fintype D] [Fintype I] [Fintype J]
variable {A : I → D → ℝ} {B : J → D → ℝ} {H : (D → ℕ) → ℝ} {N : ℕ}

def panel (D : Type) [Fintype D] (N : ℕ) : Finset (D → ℕ) :=
  insert 0 (univ.image fun w : Word D N => w.val)

def Records (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (p : D → ℕ) : Prop :=
  (∀ i, eval (A i) p ≤ H p) ∧ ∃ i, eval (A i) p = H p

def active (a : D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) :=
  {p | cost p ≤ N ∧ eval a p = H p}

def Ready (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) : Prop :=
  ∀ i, (∃ p, cost p ≤ N ∧ high A i p) ∧ dim (active (A i) H N) = Fintype.card D

def Known (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ p, cost p ≤ N → Records B H p) → ∃ e : I ≃ J, ∀ i, B (e i) = A i


theorem full_iff (a : D → ℝ) (H : (D → ℕ) → ℝ) (N : ℕ) :
    dim (active a H N) = Fintype.card D ↔
      ∀ x : D → ℝ, (∀ p, cost p ≤ N → eval a p = H p → eval x p = H p) → x = a := by
  sorry

theorem rank_necessary [Nonempty D] (data : ∀ p, Records A H p) (basis : ∀ i, ∃ p, high A i p)
    (known : Known A H N) : Ready A H N := by
  sorry

theorem eventual_ready (data : ∀ p, Records A H p) (basis : ∀ i, ∃ p, high A i p) :
    ∃ N, Ready A H N := by
  sorry
def Clique (H : (D → ℕ) → ℝ) (N : ℕ) (p : I → D → ℕ) : Prop :=
  (∀ i, cost (p i) ≤ N) ∧ ∀ i k, i ≠ k → H (p i + p k) < H (p i) + H (p k)

def Fits (H : (D → ℕ) → ℝ) (N : ℕ) (p : D → ℕ) (x : D → ℝ) : Prop :=
  ∀ q, cost q ≤ N → H (p + q) = H p + H q → eval x q = H q


omit [Fintype J] in
theorem joint_equality (data : ∀ w, cost w ≤ 2*N → Records B H w) {p q : D → ℕ}
    (hp : cost p ≤ N) (hq : cost q ≤ N) :
    H (p+q) ≤ H p + H q ∧
    (H (p+q) = H p + H q ↔ ∃ j, eval (B j) p = H p ∧ eval (B j) q = H q) := by
  sorry

omit [Fintype I] in
theorem has_clique (data : ∀ w, Records A H w) (ready : Ready A H N) :
    ∃ p : I → D → ℕ, Clique H N p := by
  sorry

theorem clique_assignment (data : ∀ w, cost w ≤ 2*N → Records B H w)
    (size : Fintype.card J ≤ Fintype.card I) {p : I → D → ℕ} (cl : Clique H N p) :
    ∃ e : I ≃ J, (∀ i j, eval (B j) (p i) = H (p i) ↔ j = e i) ∧
      ∀ i q, cost q ≤ N → (H (p i + q) = H (p i) + H q ↔ eval (B (e i)) q = H q) := by
  sorry

theorem decode_any (data : ∀ w, Records A H w) (ready : Ready A H N)
    {p : I → D → ℕ} (cl : Clique H N p) :
    ∃ e : I ≃ I, ∀ i x, Fits H N (p i) x ↔ x = A (e i) := by
  sorry

theorem doubled_suffices (data : ∀ w, Records A H w) (ready : Ready A H N) :
    Known A H (2*N) := by
  sorry

theorem least_budgets [Nonempty D] (data : ∀ w, Records A H w)
    (basis : ∀ i, ∃ p, high A i p) :
    ∃ R L : ℕ, IsLeast {n | Ready A H n} R ∧ IsLeast {n | Known A H n} L ∧
      R ≤ L ∧ L ≤ 2*R := by
  sorry

end Graviterra.Budgets

namespace Graviterra.Budgets
open Finset Capacity Facets Replication.FiniteBudget
open scoped Classical

variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {m N : ℕ}

def cheapest (P : (D → ℕ) → Prop) : ℕ := sInf {n | ∃ p, P p ∧ cost p = n}

def needs (A : Finset (D → ℝ)) (a : D → ℝ) (T : Finset D) (p : D → ℕ) :=
  strictAt A a p ∧ ∀ j ∈ T, 0 < p j

/-- Exclude empty requirements before reading the natural-number infimum. -/
def prices (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (m : ℕ) : Set ℕ :=
  {n | (∃ S, Facet H S ∧ (∃ p, S = Cut H p) ∧ n = cheapest (fun p => S = Cut H p)) ∨
    (∃ a ∈ A, ∃ T : Finset D, T.card = min (Fintype.card D) (m+1-A.card) ∧
      (∃ p, needs A a T p) ∧ n = cheapest (needs A a T))}


theorem primitive_minimum (data : covers H Set.univ A)
    {S : Set (D → ℝ)} (hs : Facet H S) {p : D → ℕ} (hp : S = Cut H p)
    (eq : cost p = cheapest (fun w => S = Cut H w)) :
    0 < cost p ∧ ∀ (k : ℕ) (q : D → ℕ), p = k • q → k = 1 := by
  sorry

/-- A price is exactly the attained minimum of a feasible requirement.
This characterization needs no global assumption on the profiles or facets. -/
theorem prices_attained (n : ℕ) :
    n ∈ prices A H m ↔
      (∃ S, Facet H S ∧ ∃ p, S = Cut H p ∧ cost p = n ∧
        ∀ q, S = Cut H q → n ≤ cost q) ∨
      (∃ a ∈ A, ∃ T : Finset D, T.card = min (Fintype.card D) (m+1-A.card) ∧
        ∃ p, needs A a T p ∧ cost p = n ∧ ∀ q, needs A a T q → n ≤ cost q) := by
  sorry

theorem prices_finite (data : covers H Set.univ A)
    (wins : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (normals : ∀ S, Facet H S → ∃ p, S = Cut H p) (m : ℕ) :
    (prices A H m).Finite ∧ (prices A H m).Nonempty := by
  sorry

variable [DecidableEq D]

theorem spare_at (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (N : ℕ) :
    Determines H m (panel D N) ↔
      (∀ S, Facet H S → ∃ p, S = Cut H p) ∧ ∀ n ∈ prices A H m, n ≤ N := by
  sorry

theorem spare_budget (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (normals : ∀ S, Facet H S → ∃ p, S = Cut H p) :
    ∃ N, IsGreatest (prices A H m) N ∧ IsLeast {n | Determines H m (panel D n)} N := by
  sorry

end Graviterra.Budgets
end

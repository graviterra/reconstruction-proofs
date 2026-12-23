module
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions
/-!
# Graviterra · Vertex costs of measurement panels
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def high (A : I → D → ℝ) (i : I) (p : D → ℕ) :=
  ∀ k, k ≠ i → eval (A k) p < eval (A i) p
end Graviterra.Capacity
end
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {D : Type} [Fintype D]

def vector (p : D → ℕ) (j : D) := (p j : ℝ)

def dim (U : Set (D → ℕ)) : ℕ := finrank ℝ (Submodule.span ℝ (vector '' U))

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {I D : Type} [Fintype I] [Fintype D]

def same {J : Type} (B : J → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  (∀ j, eval (B j) w ≤ H w) ∧ ∃ j, eval (B j) w = H w

def Determines (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ w ∈ E, same B H w) → ∃ e : I ≃ J, ∀ i, B (e i) = A i

def Forces (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ),
    (∀ w ∈ E, same B H w) → ∀ i, ∃ j, B j = A i

def shared (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  ∃ i j, i ≠ j ∧ eval (A i) w = H w ∧ eval (A j) w = H w

def active (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (U : Finset (D → ℕ)) (i : I) :=
  {w | w ∈ U ∧ eval (A i) w = H w}

end Graviterra.Ties
end
namespace Graviterra.Cyclic

def F (d p : ℕ) : ℕ :=
  let j := d / 2
  if d % 2 = 0 then (p-j).choose j + (p-j-1).choose (j-1)
  else 2 * (p-j-1).choose j

noncomputable def threshold (d k : ℕ) : ℕ := sInf {p | d ≤ p ∧ k+1 ≤ F d p}

end Graviterra.Cyclic
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity Filter
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
  {A : I → D → ℝ} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 1000000

def positions (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (S : Finset I) (E : Finset (D → ℕ)) :=
  ∀ i ∈ S, A i ∈ ({x : D → ℝ | ∀ w ∈ E, eval x w ≤ H w} : Set _).extremePoints ℝ

omit [Fintype I] in
theorem rank_iff (law : ∀ p, same A H p) (S : Finset I) (E : Finset (D → ℕ)) :
    positions A H S E ↔ ∀ i ∈ S, dim (active A H E i) = Fintype.card D := by
  sorry

variable [Nontrivial D]
theorem forcing_vertices (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p) (n : ℕ) :
    (∃ E, Forces A H E ∧ E.card ≤ n) ↔
      ∃ E, positions A H univ E ∧ Fintype.card I + E.card ≤ n := by
  sorry

theorem recovery_vertices (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p) (n : ℕ) :
    (∃ E, Determines A H E ∧ E.card ≤ n) ↔
      ∃ S E, positions A H S E ∧
        (Fintype.card I - S.card)*Fintype.card D + S.card + E.card ≤ n := by
  sorry

theorem envelope_bounds (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    (price : ℕ → ℕ)
    (steps : ∀ t, 1 ≤ t → price (t+1) ≤ price t + 1)
    (vertices : ∀ S E, positions A H S E → 0 < S.card → price S.card ≤ E.card) :
    ∀ E, (Forces A H E → Fintype.card I ≠ 0 → Fintype.card I + price (Fintype.card I) ≤ E.card) ∧
      (Determines A H E → min (Fintype.card I * Fintype.card D)
        (Fintype.card I + price (Fintype.card I)) ≤ E.card) := by
  sorry

omit [Nontrivial D] in
theorem tighten [Nonempty I] (A : I → D → ℝ) (G : (D → ℕ) → ℝ)
    (Q : Finset (D → ℕ)) (inj : Function.Injective A) (v : positions A G univ Q) :
    ∃ H, (∀ p, same A H p) ∧ (∀ i, ∃ p, high A i p) ∧ positions A H univ Q := by
  sorry

theorem envelope_reduction [Nonempty I] (price : ℕ → ℕ)
    (steps : ∀ t, 1 ≤ t → price (t+1) ≤ price t + 1)
    (bound : ∀ (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ)),
      V.Nonempty → (V : Set (D → ℝ)) ⊆
        ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ →
      price V.card ≤ Q.card)
    (realize : ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
      Q.card ≤ price (Fintype.card I)) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + price (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + price (Fintype.card I))) := by
  sorry

def basePrice (d k : ℕ) := if k ≤ 1 then d else d+1

omit [Nontrivial D] in
theorem base_bound (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : V.Nonempty) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    basePrice (Fintype.card D) V.card ≤ Q.card := by
  sorry

theorem base_examples [Nonempty I] (small : Fintype.card I ≤ Fintype.card D) :
    ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
      Q.card ≤ basePrice (Fintype.card D) (Fintype.card I) := by
  sorry

open Graviterra.Cyclic
theorem small_minima [Nonempty I] (small : Fintype.card I ≤ Fintype.card D) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  sorry

theorem cyclic_reduction [Nonempty I]
    (bound : ∀ (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ)),
      2 ≤ V.card → (V : Set (D → ℝ)) ⊆
        ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ →
      V.card+1 ≤ F (Fintype.card D) Q.card)
    (realize : Fintype.card D < Fintype.card I →
      ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
        Q.card ≤ threshold (Fintype.card D) (Fintype.card I)) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  sorry

end Graviterra.Ties
end

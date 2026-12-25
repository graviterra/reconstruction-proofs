module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions

public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Lattice.Nat
@[expose] public section
/-!
# Graviterra · Removing the empty word without changing the panel size
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def covers (H : (D → ℕ) → ℝ) (E : Set (D → ℕ)) (B : Finset (D → ℝ)) :=
  (∀ x ∈ B, ∀ w ∈ E, eval x w ≤ H w) ∧ (∀ w ∈ E, ∃ x ∈ B, eval x w = H w)

end Graviterra.Capacity
namespace Graviterra.Ties
open Finset Capacity
variable {I D : Type} [Fintype I] [Fintype D]
def same {J : Type} (B : J → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  (∀ j, eval (B j) w ≤ H w) ∧ ∃ j, eval (B j) w = H w

def Determines (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ w ∈ E, same B H w) → ∃ e : I ≃ J, ∀ i, B (e i) = A i

def Forces (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ),
    (∀ w ∈ E, same B H w) → ∀ i, ∃ j, B j = A i

end Graviterra.Ties
namespace Graviterra.Facets
open Finset Capacity
variable {D : Type} [Fintype D]
def Determines (H : (D → ℕ) → ℝ) (m : ℕ) (E : Finset (D → ℕ)) :=
  ∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B

end Graviterra.Facets
namespace Graviterra.Panel
open Finset Capacity
open scoped Classical
variable {D I : Type} [Fintype D] [Nonempty D]
  {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}
theorem replace_empty (E : Finset (D → ℕ)) :
    ∃ F : Finset (D → ℕ), 0 ∉ F ∧ F.card = E.card ∧
      (∀ w ∈ E, w ≠ 0 → w ∈ F) ∧ (0 ∈ E → F.Nonempty) := by
  sorry

theorem transfer (E : Finset (D → ℕ)) :
    ∃ F : Finset (D → ℕ), 0 ∉ F ∧ F.card = E.card ∧
      ∀ H : (D → ℕ) → ℝ, H 0 = 0 →
        (∀ (J : Type) (B : J → D → ℝ), (∀ w ∈ F, Ties.same B H w) →
          ∀ w ∈ E, Ties.same B H w) ∧
        (∀ B : Finset (D → ℝ), covers H F B → covers H E B) := by
  sorry

theorem ordinary_panels [Fintype I] (A : I → D → ℝ) (data : ∀ w, Ties.same A H w) (n : ℕ) :
    (∃ E, Ties.Determines A H E ∧ E.card = n) ↔
    (∃ E, 0 ∉ E ∧ Ties.Determines A H E ∧ E.card = n) := by
  sorry

theorem forcing_panels (A : I → D → ℝ) (data : ∀ w, Ties.same A H w) (n : ℕ) :
    (∃ E, Ties.Forces A H E ∧ E.card = n) ↔
    (∃ E, 0 ∉ E ∧ Ties.Forces A H E ∧ E.card = n) := by
  sorry

theorem spare_panels (A : Finset (D → ℝ)) (data : covers H Set.univ A) (m n : ℕ) :
    (∃ E, Facets.Determines H m E ∧ E.card = n) ↔
    (∃ E, 0 ∉ E ∧ Facets.Determines H m E ∧ E.card = n) := by
  sorry

end Graviterra.Panel
end

/-!
# Graviterra · Supplement on erasures for two probes

The first and second coordinates are indexed by false and true.
A panel is a set of nonnegative integer count vectors. Repeated rays are allowed.
-/
noncomputable section
namespace Graviterra.Panel
open Finset Capacity
open scoped Classical
variable {I : Type} {A : I → Bool → ℝ} {H : (Bool → ℕ) → ℝ}
  {E : Finset (Bool → ℕ)}

def ray (w : Bool → ℕ) : ℝ := (w true : ℝ) / ((w false : ℝ) + w true)

def outside (x : Bool → ℝ) (H : (Bool → ℕ) → ℝ)
    (E : Finset (Bool → ℕ)) (r s : ℝ) : Finset (Bool → ℕ) :=
  E.filter fun w => eval x w = H w ∧ ray w ≠ r ∧ ray w ≠ s

def Resilient (A : I → Bool → ℝ) (H : (Bool → ℕ) → ℝ)
    (E : Finset (Bool → ℕ)) (t : ℕ) : Prop :=
  ∀ F ⊆ E, E.card ≤ F.card + t → Ties.Forces A H F

def Strict (A : I → Bool → ℝ) (i : I) (w : Bool → ℕ) : Prop :=
  ∀ j, j ≠ i → eval (A j) w < eval (A i) w

def Exposed (A : I → Bool → ℝ) : Prop :=
  ∀ i, ∃ w ≠ (0 : Bool → ℕ), Strict A i w

theorem avoiding_family (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E)
    (i : I) (r s : ℝ)
    (two : ∀ w ∈ E, eval (A i) w = H w → ray w = r ∨ ray w = s) :
    ∃ B : ↥E → Bool → ℝ, (∀ w ∈ E, Ties.same B H w) ∧ ∀ j, B j ≠ A i := by
  sorry

theorem forces_iff (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E) :
    Ties.Forces A H E ↔ ∀ i : I, ∀ r s : ℝ, (outside (A i) H E r s).Nonempty := by
  sorry

theorem resilient_iff (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E) (t : ℕ) :
    Resilient A H E t ↔ ∀ i : I, ∀ r s : ℝ, t < (outside (A i) H E r s).card := by
  sorry

theorem singleton_minimum (x : Bool → ℝ) (t : ℕ) :
    IsLeast {n : ℕ | ∃ E, 0 ∉ E ∧ Resilient (fun _ : Unit => x) (eval x) E t ∧ E.card = n}
      (t + 3) := by
  sorry

variable [Fintype I]

theorem trim (data : ∀ w ∈ E, Ties.same A H w) (pos : 0 ∉ E)
    (ex : Exposed A) (t : ℕ) (h : Resilient A H E t) :
    ∃ F ⊆ E, Ties.Forces A H F ∧ F.card + Fintype.card I * t = E.card := by
  sorry

theorem extend_once (data : ∀ w, Ties.same A H w) (pos : 0 ∉ E) (ex : Exposed A)
    (t : ℕ) (h : Resilient A H E t) :
    ∃ F, E ⊆ F ∧ 0 ∉ F ∧ Resilient A H F (t + 1) ∧ F.card = E.card + Fintype.card I := by
  sorry

theorem spectrum (data : ∀ w, Ties.same A H w) (ex : Exposed A) (n t : ℕ) :
    (∃ E, 0 ∉ E ∧ Resilient A H E t ∧ E.card = n) ↔
    (∃ F, Ties.Forces A H F ∧ F.card + Fintype.card I * t = n) := by
  sorry

theorem minimum (data : ∀ w, Ties.same A H w) (ex : Exposed A) (m t : ℕ)
    (base : IsLeast {n : ℕ | ∃ E, Ties.Forces A H E ∧ E.card = n} m) :
    IsLeast {n : ℕ | ∃ E, 0 ∉ E ∧ Resilient A H E t ∧ E.card = n}
      (m + Fintype.card I * t) := by
  sorry

theorem attainable (data : ∀ w, Ties.same A H w) (ex : Exposed A) (t : ℕ) :
    ∃ E, 0 ∉ E ∧ Resilient A H E t ∧ E.card = Fintype.card I * (t + 3) := by
  sorry

theorem exact_cost (data : ∀ w, Ties.same A H w) (ex : Exposed A) :
    ∃ m ≤ Fintype.card I * 3,
      IsLeast {n : ℕ | ∃ E, Ties.Forces A H E ∧ E.card = n} m ∧
      ∀ t : ℕ, IsLeast {n : ℕ | ∃ E, 0 ∉ E ∧ Resilient A H E t ∧ E.card = n}
        (m + Fintype.card I * t) := by
  sorry

end Graviterra.Panel
end

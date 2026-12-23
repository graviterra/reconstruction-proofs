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
@[expose] public section
/-!
# Graviterra · Facet costs under spare capacity
Michael J Reale, Ph.D. and ChatGPT Astra (AI) 
-/
noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def covers (H : (D → ℕ) → ℝ) (E : Set (D → ℕ)) (B : Finset (D → ℝ)) :=
  (∀ x ∈ B, ∀ w ∈ E, eval x w ≤ H w) ∧ (∀ w ∈ E, ∃ x ∈ B, eval x w = H w)

def strictAt (A : Finset (D → ℝ)) (a : D → ℝ) (w : D → ℕ) :=
  ∀ x ∈ A, x ≠ a → eval x w < eval a w

end Graviterra.Capacity
namespace Graviterra.Facets
open Finset Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 900000

def CompletePanel (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ x, (∀ w ∈ E, eval x w ≤ H w) → ∀ v, eval x v ≤ H v

def Determines (H : (D → ℕ) → ℝ) (m : ℕ) (E : Finset (D → ℕ)) :=
  ∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B

theorem remove_strict (data : covers H Set.univ A) (all : CompletePanel H E)
    {a : D → ℝ} (ha : a ∈ A) {p : D → ℕ} (wins : strictAt A a p)
    {j k : D} (ne : j ≠ k) (jp : 0 < p j) (kp : 0 < p k) :
    CompletePanel H (E.erase p) := by
  sorry

omit [DecidableEq D] in
theorem upper {m : ℕ} (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (all : CompletePanel H E) :
    ∃ F : Finset (D → ℕ), F.card ≤ E.card + A.card ∧ Determines H m F := by
  sorry

theorem lower [Nontrivial D] {m : ℕ} (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (det : Determines H m E) :
    ∃ F : Finset (D → ℕ), F ⊆ E ∧ CompletePanel H F ∧ F.card + A.card ≤ E.card := by
  sorry

theorem sharp [Nontrivial D] {m : ℕ} (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (n : ℕ) :
    (∃ E : Finset (D → ℕ), E.card ≤ n ∧ Determines H m E) ↔
    (∃ F : Finset (D → ℕ), F.card + A.card ≤ n ∧ CompletePanel H F) := by
  sorry

end Graviterra.Facets
namespace Graviterra.Facets
open Finset Graviterra.Capacity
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

def Essential (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  CompletePanel H E ∧ ∀ p ∈ E, ¬CompletePanel H (E.erase p)

theorem reduce (rep : CompletePanel H E) :
    ∃ B : Finset (D → ℕ), B ⊆ E ∧ Essential H B := by
  sorry

theorem indexed (data : covers H Set.univ A) (rep : Essential H E)
    {S : Set (D → ℝ)} :
    Facet H S ↔ ∃ p ∈ E, S = Cut H p := by
  sorry

theorem finite_facets (data : covers H Set.univ A) (rep : Essential H E) :
    {S | Facet H S}.Finite ∧ {S | Facet H S}.ncard = E.card := by
  sorry

theorem facet_cost [Nontrivial D] [DecidableEq D] {m : ℕ}
    (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (rep : ∃ B : Finset (D → ℕ), CompletePanel H B) (n : ℕ) :
    (∃ E : Finset (D → ℕ), E.card ≤ n ∧ Determines H m E) ↔
      {S | Facet H S}.ncard + A.card ≤ n := by
  sorry

theorem all_facets (data : covers H Set.univ A) (rep : ∃ B, CompletePanel H B) :
    CompletePanel H E ↔ ∀ S, Facet H S → ∃ p ∈ E, S = Cut H p := by
  sorry

end Graviterra.Facets
namespace Graviterra.Facets
open Finset Filter Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}
theorem downward (data : covers H Set.univ A) :
    P H = {x | ∃ y ∈ convexHull ℝ (A : Set (D → ℝ)), x ≤ y} := by
  sorry

theorem vertices_subset (data : covers H Set.univ A) :
    (P H).extremePoints ℝ ⊆ (A : Set (D → ℝ)) := by
  sorry

theorem vertices (data : covers H Set.univ A)
    (wins : ∀ a ∈ A, ∃ p, strictAt A a p ∧ ∀ j, 0 < p j) :
    (P H).extremePoints ℝ = (A : Set (D → ℝ)) := by
  sorry

theorem extend_face (data : covers H Set.univ A)
    {S : Set (D → ℝ)} (h : ProperFace H S) : ∃ F, Facet H F ∧ S ⊆ F := by
  sorry

theorem facets_iff (data : covers H Set.univ A) :
    CompletePanel H E ↔ ∀ S, Facet H S → ∃ p ∈ E, S = Cut H p := by
  sorry

theorem spare_facets [DecidableEq D] {m : ℕ} (room : A.card < m)
    (data : covers H Set.univ A) (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) :
    Determines H m E ↔
      (∀ S, Facet H S → ∃ p ∈ E, S = Cut H p) ∧
      (∀ a ∈ A, ∀ T : Finset D, T.card + A.card ≤ m+1 →
        ∃ w ∈ E, strictAt A a w ∧ ∀ j ∈ T, 0 < w j) := by
  sorry

theorem cuts_finite (data : covers H Set.univ A) : (Set.range (Cut H)).Finite := by
  sorry

theorem panel_iff_normals (data : covers H Set.univ A) :
    (∃ B, CompletePanel H B) ↔ ∀ S, Facet H S → ∃ p, S = Cut H p := by
  sorry

theorem exact_price [Nontrivial D] [DecidableEq D] {m : ℕ}
    (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (n : ℕ) :
    (∃ E : Finset (D → ℕ), E.card ≤ n ∧ Determines H m E) ↔
      (∀ S, Facet H S → ∃ p, S = Cut H p) ∧ {S | Facet H S}.ncard + A.card ≤ n := by
  sorry

theorem expose_vertex (data : covers H Set.univ A) {a : D → ℝ}
    (h : a ∈ (P H).extremePoints ℝ) :
    a ∈ A ∧ ∃ w, strictAt A a w ∧ ∀ j, 0 < w j := by
  sorry

end Graviterra.Facets

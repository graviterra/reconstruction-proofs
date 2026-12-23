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
# Graviterra · Sharp maximum under spare capacity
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
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 900000

def CompletePanel (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ x, (∀ w ∈ E, eval x w ≤ H w) → ∀ v, eval x v ≤ H v

def Determines (H : (D → ℕ) → ℝ) (m : ℕ) (E : Finset (D → ℕ)) :=
  ∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B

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

end Graviterra.Facets
namespace Graviterra.Cyclic
def F (d p : ℕ) : ℕ :=
  let j := d / 2
  if d % 2 = 0 then (p-j).choose j + (p-j-1).choose (j-1)
  else 2 * (p-j-1).choose j

noncomputable def threshold (d k : ℕ) : ℕ := sInf {p | d ≤ p ∧ k+1 ≤ F d p}

end Graviterra.Cyclic
namespace Graviterra.LinearBound
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
theorem real_bound (K : Type) [Fintype K] (a : K → D → ℝ) (G : K → ℝ)
    (V : Finset (D → ℝ)) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w, (∑ j, a w j * x j) ≤ G w} : Set _).extremePoints ℝ) :
    V.card ≤ F (Fintype.card D) (Fintype.card K) := by
  sorry

end Graviterra.LinearBound
namespace Graviterra.Facets.Polar
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
variable {y z : D → ℝ}
def pair (x y : D → ℝ) := ∑ j, x j * y j

def dual (A : Finset (D → ℝ)) (z : D → ℝ) : Set (D → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ ∀ a ∈ A, pair (a-z) y ≤ 1}

def scaled (H : (D → ℕ) → ℝ) (z : D → ℝ) (p : D → ℕ) :=
  fun j => (p j:ℝ) / (H p - eval z p)

theorem polar_vertices (data : covers H Set.univ A) (rep : Essential H E)
    (interior : ∀ p : D → ℕ, p ≠ 0 → eval z p < H p) :
    ∃ V : Finset (D → ℝ), V.card = E.card + 1 ∧
      (V : Set (D → ℝ)) ⊆ (dual A z).extremePoints ℝ := by
  sorry

end Graviterra.Facets.Polar
namespace Graviterra.Facets.Polar
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
variable {y z : D → ℝ}
theorem panel_hull (data : covers H Set.univ A) (rep : CompletePanel H E)
    (interior : ∀ p : D → ℕ, p ≠ 0 → eval z p < H p) :
    dual A z = convexHull ℝ (insert 0 (scaled H z '' (E : Set (D → ℕ)))) := by
  sorry

theorem needed_below (data : covers H Set.univ A) (rep : CompletePanel H E)
    (below : ∀ a ∈ A, ∀ j, z j < a j)
    (hy : y ∈ (dual A z).extremePoints ℝ) :
    y = 0 ∨ ∃ p ∈ E, p ≠ 0 ∧ y = scaled H z p := by
  sorry

end Graviterra.Facets.Polar
namespace Graviterra.Facets.Polar
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
variable {y z : D → ℝ}
theorem enclose (data : covers H Set.univ A) (below : ∀ a ∈ A, ∀ j, z j < a j)
    (all : (dual A z).extremePoints ℝ ⊆ insert 0 (scaled H z '' (E : Set (D → ℕ)))) :
    CompletePanel H E := by
  sorry

end Graviterra.Facets.Polar
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}
theorem bounds (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (rep : Essential H E) :
    threshold (Fintype.card D) A.card ≤ E.card ∧
      E.card+1 ≤ F (Fintype.card D) (A.card + Fintype.card D) := by
  sorry

theorem facet_interval (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (normals : ∀ S, Facet H S → ∃ p, S = Cut H p) :
    threshold (Fintype.card D) A.card ≤ {S | Facet H S}.ncard ∧
      {S | Facet H S}.ncard + 1 ≤ F (Fintype.card D) (A.card + Fintype.card D) := by
  sorry

theorem panel_interval [DecidableEq D] {m n : ℕ} (spare : A.card < m)
    (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (least : IsLeast {t | ∃ E : Finset (D → ℕ), Determines H m E ∧ E.card = t} n) :
    A.card + threshold (Fintype.card D) A.card ≤ n ∧
      n + 1 ≤ A.card + F (Fintype.card D) (A.card + Fintype.card D) := by
  sorry

end Graviterra.Facets
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {V : Finset (D → ℝ)}
open Graviterra.Facets.Polar
theorem dual_bound (A : Finset (D → ℝ)) (z : D → ℝ)
    (sub : (V : Set _) ⊆ (dual A z).extremePoints ℝ) :
    V.card ≤ F (Fintype.card D) (A.card + Fintype.card D) := by
  sorry

theorem mandatory {k : ℕ} (small : A.card ≤ k) (data : covers H Set.univ A)
    (size : V.card = F (Fintype.card D) (k+Fintype.card D))
    (sub : (V : Set _) ⊆ (dual A 0).extremePoints ℝ) :
    A.card = k ∧ ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j := by
  sorry

end Graviterra.Facets
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
theorem attain (D : Type) [Fintype D] [Nontrivial D] (k : ℕ) (hk : 0 < k) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (V : Finset (D → ℝ)),
      A.card ≤ k ∧ (∀ a ∈ A, ∀ j, 0 < a j) ∧ covers H Set.univ A ∧
      V.card = F (Fintype.card D) (k+Fintype.card D) ∧
      (V : Set _) ⊆ (Polar.dual A 0).extremePoints ℝ ∧
      ∀ v ∈ V, v ≠ 0 → ∃ p : D → ℕ, p ≠ 0 ∧ v = Polar.scaled H 0 p := by
  sorry

end Graviterra.Facets
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
theorem attain_integral (D : Type) [Fintype D] [Nontrivial D] (k : ℕ) (hk : 0 < k) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (V : Finset (D → ℝ)),
      A.card ≤ k ∧ (∀ a ∈ A, ∀ j, 0 < a j) ∧ covers H Set.univ A ∧
      V.card = F (Fintype.card D) (k+Fintype.card D) ∧
      (V : Set _) ⊆ (Polar.dual A 0).extremePoints ℝ ∧
      (∀ v ∈ V, v ≠ 0 → ∃ p : D → ℕ, p ≠ 0 ∧ v = Polar.scaled H 0 p) ∧
      ∀ a ∈ A, ∀ j, ∃ n : ℕ, a j = n := by
  sorry

end Graviterra.Facets
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Cyclic
open scoped Classical
theorem integral_max (D : Type) [Fintype D] [Nontrivial D] [DecidableEq D] {k m : ℕ}
    (positive : 0 < k) (spare : k < m) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      (∀ a ∈ A, ∀ j, 0 < a j ∧ ∃ n : ℕ, a j = n) ∧
      IsLeast {t | ∃ E : Finset (D → ℕ), Determines H m E ∧ E.card = t}
        (k + F (Fintype.card D) (k + Fintype.card D) - 1) := by
  sorry

theorem spare_maximum (D : Type) [Fintype D] [Nontrivial D] [DecidableEq D] {k m : ℕ}
    (positive : 0 < k) (spare : k < m) :
    IsGreatest {n | ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      IsLeast {t | ∃ E : Finset (D → ℕ), Determines H m E ∧ E.card = t} n}
      (k + F (Fintype.card D) (k + Fintype.card D) - 1) := by
  sorry

theorem hundred_profiles :
    ∃ (A : Finset (Fin 4 → ℝ)) (H : (Fin 4 → ℕ) → ℝ),
      A.card = 100 ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      (∀ a ∈ A, ∀ j, 0 < a j ∧ ∃ n : ℕ, a j = n) ∧
      IsLeast {t | ∃ E : Finset (Fin 4 → ℕ), Determines H 101 E ∧ E.card = t} 5351 := by
  sorry

theorem spare_plane {k m : ℕ} (pos : 0 < k) (room : k < m) :
    IsLeast {n | ∃ (A : Finset (Fin 2 → ℝ)) (H : (Fin 2 → ℕ) → ℝ) (E : Finset (Fin 2 → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ Determines H m E ∧ E.card = n}
      (2*k+1) := by
  sorry

end Graviterra.Facets
end

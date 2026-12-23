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
# Graviterra · Sharp minimum under spare capacity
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
namespace Graviterra.Facets
open Finset
open scoped Classical
variable {D : Type} [Fintype D]
def coord (j : D) := fun i : D => if i = j then 1 else (0:ℕ)

end Graviterra.Facets
namespace Graviterra.Sweep
open Finset Graviterra.Capacity
open scoped Classical
section
def value {d : ℕ} (a : ℕ → Fin (d+1) → ℤ) (x : Fin (d+1) → ℝ) (i : ℕ) : ℝ :=
  ∑ j, (a i j:ℝ)*x j

def valid {d : ℕ} (a : ℕ → Fin (d+1) → ℤ) (p : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x : Fin (d+1) → ℝ, (∀ i ∈ S, value a x i = 0) ∧
    ∀ i ∈ Finset.range p, i ∉ S → 0 < value a x i

end
section
variable {D : Finset ℕ}

def valD (b : ℕ → ↥D → ℤ) (x : ↥D → ℝ) (i : ℕ) : ℝ :=
  ∑ j, (b i j : ℝ) * x j

def validD (b : ℕ → ↥D → ℤ) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x : ↥D → ℝ, (∀ i ∈ S, valD b x i = 0) ∧
    ∀ i ∈ range n, i ∉ S → 0 < valD b x i

end
section
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D}
set_option maxHeartbeats 1400000


abbrev Rest {D : Finset ℕ} (j : ↥D) := {t : ↥D // t ≠ j}

def elev (j : ↥D) (w : Rest j → ℕ) (s : ↥D → ℝ) : ℝ :=
  (∑ t : Rest j, (w t : ℝ) * s t.val) - s j

def liftAt (j : ↥D) (w : Rest j → ℕ) (x : Rest j → ℝ) (i : ↥D) : ℝ :=
  if h : i = j then -1 - eval x w else -x ⟨i,h⟩

def chartRow (b : ℕ → ↥D → ℤ) (j : ↥D) (w : Rest j → ℕ) (i : ℕ) (t : Rest j) : ℕ :=
  (b i t.val + (w t : ℤ) * b i j).toNat

def rhs (b : ℕ → ↥D → ℤ) (j : ↥D) (i : ℕ) : ℝ := -(b i j : ℝ)

end
section
variable {I : Type} [Fintype I] {n : ℕ}

def region (n : ℕ) (r : ℕ → I → ℕ) (g : ℕ → ℝ) : Set (I → ℝ) :=
  {x | ∀ i ∈ range n, eval x (r i) ≤ g i}

end
end Graviterra.Sweep
namespace Graviterra.Sweep
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
theorem sweep (d p k : ℕ) (hd : 2 ≤ d) (hk : d < k) (hp : d < p)
    (enough : k < Graviterra.Cyclic.F d p) :
    ∃ n : ℕ, d+1 < n ∧ n ≤ p ∧ ∃ a : ℕ → Fin (d+1) → ℤ,
      (∀ T ⊆ Finset.range n, T.card = d+1 → ∀ x, (∀ i ∈ T, value a x i = 0) → x = 0) ∧
      ∃ V : Finset (Finset ℕ), (∀ S, S ∈ V ↔ S ⊆ Finset.range n ∧ S.card = d ∧ valid a n S) ∧
      k < V.card ∧ ∃ D ⊆ Finset.range n, D.card = d+1 ∧ V.card - k ≤ (V.filter (· ⊆ D)).card := by
  sorry

end Graviterra.Sweep
namespace Graviterra.Sweep
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {d n : ℕ} (a : ℕ → Fin (d+1) → ℤ)
  (gp : ∀ T ⊆ Finset.range n, T.card = d+1 → ∀ x, (∀ i ∈ T, value a x i = 0) → x = 0)
  (D : Finset ℕ) (sub : D ⊆ Finset.range n) (card : D.card = d+1)

include gp sub card in
theorem transform :
    ∃ b : ℕ → ↥D → ℤ, (∀ i : ↥D, b i i = 1) ∧
      (∀ i j : ↥D, i ≠ j → b i j = 0) ∧
      (∀ i ∈ Finset.range n, i ∉ D → ∀ j : ↥D, b i j ≠ 0) ∧
      (∀ T ⊆ Finset.range n, T.card = d+1 → ∀ x, (∀ i ∈ T, valD b x i = 0) → x = 0) ∧
      (∀ S, valid a n S ↔ validD b n S) := by
  sorry

end Graviterra.Sweep
namespace Graviterra.Sweep
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D}
variable {T : Finset (Finset ℕ)}
theorem slopes (sub : D ⊆ range n)
    (diag : ∀ i : ↥D, b i i = 1) (off : ∀ i t : ↥D, i ≠ t → b i t = 0)
    (good : ∀ S ∈ T, validD b n S) (chosen : D.erase j.val ∈ T) :
    ∃ w : Rest j → ℕ,
      (∀ t : Rest j, w t = 0 ↔ D.erase t.val.val ∈ T) ∧
      (∀ i ∈ range n, ∀ t : Rest j, 0 ≤ b i t.val + (w t : ℤ)*b i j) ∧
      (∀ i ∈ range n, i ∉ D → ∀ t : Rest j, 0 < b i t.val + (w t : ℤ)*b i j) := by
  sorry

end Graviterra.Sweep
namespace Graviterra.Sweep
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D} {w : Rest j → ℕ}
theorem count_slice (hd : D.card = d+1) (hn : d+1 ≤ n)
    (gp : ∀ T ⊆ range n, T.card = d+1 → ∀ x, (∀ i ∈ T, valD b x i = 0) → x = 0)
    (ok : ∀ i ∈ range n, ∀ t : Rest j, 0 ≤ b i t.val + (w t : ℤ)*b i j)
    (U : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ U ↔ S ⊆ range n ∧ S.card = d ∧ ∃ s, elev j w s = 1 ∧
      (∀ i ∈ S, valD b s i = 0) ∧ ∀ i ∈ range n, i ∉ S → 0 < valD b s i) :
    ∃ V : Finset (Rest j → ℝ), V.card = U.card ∧
      (V : Set (Rest j → ℝ)) = (region n (chartRow b j w) (rhs b j)).extremePoints ℝ := by
  sorry

end Graviterra.Sweep
namespace Graviterra.Sweep
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {I : Type} [Fintype I] {n : ℕ}
theorem region_words (n : ℕ) (r : ℕ → I → ℕ) (g : ℕ → ℝ) :
    ∃ G : (I → ℕ) → ℝ, region n r g =
      {x : I → ℝ | ∀ w ∈ (range n).image r, eval x w ≤ G w} := by
  sorry

end Graviterra.Sweep
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D]
theorem improve (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ))
    (rows : ∀ j, coord j ∈ Q) (x : D → ℝ) (hx : ∀ w ∈ Q, eval x w ≤ G w) (p : D → ℕ) :
    ∃ z ∈ ({y : D → ℝ | ∀ w ∈ Q, eval y w ≤ G w} : Set _).extremePoints ℝ,
      eval x p ≤ eval z p := by
  sorry

theorem attainment (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : V.Nonempty) (rows : ∀ j, coord j ∈ Q)
    (vertices : (V : Set (D → ℝ)) =
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    ∃ H : (D → ℕ) → ℝ, covers H Set.univ V ∧
      (∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) ∧ CompletePanel H Q := by
  sorry

end Graviterra.Facets
namespace Graviterra.Sweep
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D}
theorem trim {k : ℕ} (hk : 0 < k) (hn : d+1 ≤ n)
    (a : ℕ → Fin (d+1) → ℤ)
    (gp : ∀ U ⊆ range n, U.card = d+1 → ∀ x, (∀ i ∈ U, value a x i = 0) → x = 0)
    (V : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ V ↔ S ⊆ range n ∧ S.card = d ∧ valid a n S)
    (excess : k < V.card) (sub : D ⊆ range n) (card : D.card = d+1)
    (room : V.card - k ≤ (V.filter (· ⊆ D)).card) :
    ∃ (j : ↥D) (A : Finset (Rest j → ℝ)) (H : (Rest j → ℕ) → ℝ) (E : Finset (Rest j → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧ (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ i, 0 < w i) ∧
      CompletePanel H E ∧ E.card ≤ n ∧ (∀ a ∈ A, ∀ t, ∃ q : ℚ, a t = q) := by
  sorry

end Graviterra.Sweep
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {k p : ℕ}
theorem transfer (e : Fintype.card I = Fintype.card D)
    (V : Finset (I → ℝ)) (H : (I → ℕ) → ℝ) (E : Finset (I → ℕ))
    (size : V.card = k) (data : covers H Set.univ V)
    (ha : ∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) (full : CompletePanel H E)
    (le : E.card ≤ p) :
    ∃ (A : Finset (D → ℝ)) (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)),
      A.card = k ∧ covers G Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel G Q ∧ Q.card ≤ p := by
  sorry

end Graviterra.Facets
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {k p : ℕ}
theorem whole_basis (V : Finset (I → ℝ)) (H : (I → ℕ) → ℝ) (E : Finset (I → ℕ))
    (data : covers H Set.univ V)
    (ha : ∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) (full : CompletePanel H E)
    (rat : ∀ a ∈ V, ∀ j, ∃ q : ℚ, a j = q) :
    ∃ (A : Finset (I → ℝ)) (G : (I → ℕ) → ℝ), A.card = V.card ∧ covers G Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel G E ∧
      ∀ a ∈ A, ∀ j, ∃ n : ℕ, a j = n := by
  sorry

theorem transfer_whole (e : Fintype.card I = Fintype.card D)
    (V : Finset (I → ℝ)) (H : (I → ℕ) → ℝ) (E : Finset (I → ℕ))
    (size : V.card = k) (data : covers H Set.univ V)
    (ha : ∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) (full : CompletePanel H E)
    (le : E.card ≤ p) (whole : ∀ a ∈ V, ∀ j, ∃ n : ℕ, a j = n) :
    ∃ (A : Finset (D → ℝ)) (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)),
      A.card = k ∧ covers G Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel G Q ∧ Q.card ≤ p ∧
      ∀ a ∈ A, ∀ j, ∃ n : ℕ, a j = n := by
  sorry

end Graviterra.Facets
namespace Graviterra.Facets
open Finset Graviterra.Capacity Graviterra.Facets Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
theorem fill_gaps (k p : ℕ) (large : Fintype.card D < k)
    (enough : threshold (Fintype.card D) k ≤ p) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel H Q ∧ Q.card ≤ p ∧
      ∀ a ∈ A, ∀ i, ∃ z : ℕ, a i = z := by
  sorry

theorem spare_minimum [DecidableEq D] {k m : ℕ} (positive : 0 < k) (spare : k < m) :
    IsLeast {n | ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ Determines H m E ∧ E.card = n}
      (k + threshold (Fintype.card D) k) := by
  sorry

theorem integer_panel (k : ℕ) (hk : 0 < k) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      CompletePanel H E ∧ E.card ≤ threshold (Fintype.card D) k ∧
      ∀ a ∈ A, ∀ i, ∃ z : ℕ, a i = z := by
  sorry

theorem integer_minimum [DecidableEq D] {k m : ℕ} (positive : 0 < k) (spare : k < m) :
    ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ),
      A.card = k ∧ covers H Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
      (∀ a ∈ A, ∀ i, ∃ z : ℕ, a i = z) ∧
      {S | Facet H S}.ncard = threshold (Fintype.card D) k ∧
      IsLeast {t | ∃ E : Finset (D → ℕ), Determines H m E ∧ E.card = t}
        (k + threshold (Fintype.card D) k) := by
  sorry

end Graviterra.Facets
end

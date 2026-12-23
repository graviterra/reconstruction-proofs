module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Powerset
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
# Graviterra · Integer moment construction of small measurement panels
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

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Cyclic
open Finset
open scoped Classical
def blocks (d p b : ℕ) := ((range p).powersetCard d).filter
  (fun S => ∀ t ∈ range p, t ∉ S → (S.filter (t < ·)).card % 2 = b)

theorem even_count (d p : ℕ) (hd : d ≤ p) :
    (p - (d+1)/2).choose (d/2) ≤ (blocks d p 0).card := by
  sorry

theorem alternating_count (d p : ℕ) (hd : 2 ≤ d) (hp : d < p) :
    F d p ≤ (blocks d p 0 ∪ blocks d p 1).card := by
  sorry

theorem patterns {I : Type} [Fintype I] (d p : ℕ) (hd : 2 ≤ d) (hp : d < p)
    (k : Fintype.card I + 1 ≤ F d p) :
    ∃ R : I → Finset ℕ, Function.Injective R ∧
      (∀ i, (R i).card = d) ∧ (∀ i, R i ⊆ range p) ∧
      (∀ i, R i ≠ range d) ∧
      ∀ i, ∀ a ∈ range p, a ∉ R i → ∀ b ∈ range p, b ∉ R i →
        ((R i).filter (a < ·)).card % 2 = ((R i).filter (b < ·)).card % 2 := by
  sorry

end Graviterra.Cyclic
end
noncomputable section
namespace Graviterra.Sign
open Finset
open scoped Classical
theorem signs {p : ℕ} {S : Finset ℕ}
    (par : ∀ a ∈ Finset.range p, a ∉ S → ∀ b ∈ Finset.range p, b ∉ S →
      (S.filter (a < ·)).card % 2 = (S.filter (b < ·)).card % 2) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t ∈ Finset.range p, 0 ≤ s * ∏ n ∈ S, ((t:ℝ) - n) := by
  sorry

theorem margin {p : ℕ} {S : Finset ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (nn : ∀ t ∈ Finset.range p, 0 ≤ s * ∏ n ∈ S, ((t:ℝ) - n))
    (i : ℕ) (hi : i ∈ Finset.range p) (miss : i ∉ S) :
    1 ≤ s * ∏ n ∈ S, ((i:ℝ) - n) := by
  sorry

theorem polynomial {p : ℕ} {S : Finset ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (nn : ∀ t ∈ Finset.range p, 0 ≤ s * ∏ n ∈ S, ((t:ℝ) - n)) :
    ∃ f : Polynomial ℝ, f.natDegree = S.card ∧ f.leadingCoeff = s ∧
      (∀ i : ℕ, f.eval (i:ℝ) = 0 ↔ i ∈ S) ∧
      (∀ i : ℕ, f.eval (i:ℝ) = s * ∏ n ∈ S, ((i:ℝ) - n)) ∧
      (∀ i ∈ Finset.range p, i ∉ S → 1 ≤ f.eval (i:ℝ)) := by
  sorry

end Graviterra.Sign
end
noncomputable section
namespace Graviterra.Ties
open Finset
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
theorem moment_realization (d p : ℕ) (hd : 2 ≤ d) (hp : d ≤ p)
    (eqd : Fintype.card D = d) (R : I → Finset ℕ) (s : I → ℝ)
    (distinct : Function.Injective R) (size : ∀ i, (R i).card = d)
    (sub : ∀ i, R i ⊆ range p) (omitFirst : ∀ i, R i ≠ range d)
    (sign : ∀ i, s i = 1 ∨ s i = -1)
    (nonneg : ∀ i, ∀ t ∈ range p, 0 ≤ s i * ∏ n ∈ R i, ((t:ℝ) - n)) :
    ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧ Q.card ≤ p := by
  sorry

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Ties
open Finset
open scoped Classical
open Graviterra.Cyclic Graviterra.Capacity
theorem signed_selection {I : Type} [Fintype I] (d p : ℕ) (hd : 2 ≤ d) (hp : d < p)
    (k : Fintype.card I + 1 ≤ F d p) :
    ∃ (R : I → Finset ℕ) (s : I → ℝ), Function.Injective R ∧
      (∀ i, (R i).card = d) ∧ (∀ i, R i ⊆ range p) ∧
      (∀ i, R i ≠ range d) ∧ (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, ∀ t ∈ range p, 0 ≤ s i * ∏ n ∈ R i, ((t:ℝ) - n) := by
  sorry

variable {I D : Type} [Fintype I] [Fintype D] [Nontrivial D] [Nonempty I]
theorem vertex_realization :
    ∃ A : I → D → ℝ, ∃ G Q, Function.Injective A ∧ positions A G univ Q ∧
      Q.card ≤ threshold (Fintype.card D) (Fintype.card I) := by
  sorry

theorem panels_exist :
    ∃ A : I → D → ℝ, ∃ H, (∀ p, same A H p) ∧ (∀ i, ∃ p, high A i p) ∧
      (∃ E, Forces A H E ∧ E.card ≤ Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
      (∃ E, Determines A H E ∧ E.card ≤ min (Fintype.card I * Fintype.card D)
        (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  sorry

theorem cyclic_minima
    (bound : ∀ (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ)),
      2 ≤ V.card → (V : Set (D → ℝ)) ⊆
        ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ →
      V.card+1 ≤ F (Fintype.card D) Q.card) :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  sorry

end Graviterra.Ties
end

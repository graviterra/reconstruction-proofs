module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Closure
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! Graviterra · Real score tests and introductory examples. -/
@[expose] public section
namespace Replication
open Finset
variable {X W : Type*}
def Hidden (s : W → X → ℝ) (A : Finset X) (x : X) : Prop :=
  ∀ t, ∃ a ∈ A, s t x ≤ s t a

def Realizes (s : W → X → ℝ) (c : ClosureOperator (Finset X)) : Prop :=
  ∀ A x, x ∈ c A ↔ Hidden s A x

structure Experiment (s : W → X → ℝ) : Prop where
  available : Nonempty W
  nonneg : ∀ t x, 0 ≤ s t x
  product : ∀ t u, ∃ w, ∀ x, s w x = s t x * s u x
  distinguishes : ∀ x y, (∀ t, s t x = s t y) → x = y


end Replication
namespace Replication
open Finset
variable {X : Type*} [DecidableEq X]
def AntiExchange (c : ClosureOperator (Finset X)) : Prop :=
  ∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
    x ∈ c (insert y A) → y ∈ c (insert x A) → x = y

def extreme (c : ClosureOperator (Finset X)) (D : Finset X) : Finset X :=
  D.filter fun x => x ∉ c (D.erase x)


end Replication
namespace Replication
open Finset
universe u v

variable {X : Type u} {W : Type v} {s : W → X → ℝ}

structure AdditiveFamily (s : W → X → ℝ) : Prop where
  available : Nonempty W
  append : ∀ t u, ∃ w, ∀ x, s w x = s t x + s u x
  distinguishes : ∀ x y, (∀ t, s t x = s t y) → x = y


theorem additive_exp (a : AdditiveFamily s) :
    Experiment (fun t x => Real.exp (s t x)) ∧
      ∀ A x, Hidden (fun t x => Real.exp (s t x)) A x ↔ Hidden s A x := by
  sorry

theorem additive_missing_empty (a : AdditiveFamily s) {c : ClosureOperator (Finset X)}
    (h : Realizes s c) : c ∅ = ∅ := by
  sorry

variable [DecidableEq X]

theorem additive_antiExchange (a : AdditiveFamily s) {c : ClosureOperator (Finset X)}
    (h : Realizes s c) : AntiExchange c := by
  sorry

variable [Fintype X]

theorem additive_classification (c : ClosureOperator (Finset X)) :
    (∃ (T : Type u) (p : T → X → ℝ), AdditiveFamily p ∧ Realizes p c) ↔
      c ∅ = ∅ ∧ AntiExchange c := by
  sorry

end Replication

namespace Replication
open Finset
universe u v
variable {X : Type u} {W : Type v} {s : W → X → ℝ}
def Seen (s : W → X → ℝ) (A : Finset X) (t : W) (v : ℝ) : Prop :=
  ∃ a ∈ A, v ≤ s t a

/-- A strict winner against all other members of a reference family. -/
def Winner (s : W → X → ℝ) (A : Finset X) (x : X) : Prop :=
  x ∈ A ∧ ∃ t, ∀ a ∈ A, a ≠ x → s t a < s t x

variable [Fintype X]

noncomputable def pool (s : W → X → ℝ) (A : Finset X) : Finset X := by
  classical
  exact univ.filter (Hidden s A)

lemma mem_pool {A : Finset X} {x : X} : x ∈ pool s A ↔ Hidden s A x := by
  classical
  simp [pool]

noncomputable def hull (s : W → X → ℝ) : ClosureOperator (Finset X) :=
  ClosureOperator.mk' (pool s)
    (by
      intro A B sub x hx
      apply mem_pool.mpr
      intro t
      obtain ⟨a, ha, le⟩ := mem_pool.mp hx t
      exact ⟨a, sub ha, le⟩)
    (fun _ x hx => mem_pool.mpr fun _ => ⟨x, hx, le_rfl⟩)
    (by
      intro A x hx
      apply mem_pool.mpr
      intro t
      obtain ⟨y, hy, xy⟩ := mem_pool.mp hx t
      obtain ⟨a, ha, ya⟩ := mem_pool.mp hy t
      exact ⟨a, ha, xy.trans ya⟩)


theorem seen_iff_hull (A B : Finset X) :
    Seen s A = Seen s B ↔ hull s A = hull s B := by
  sorry

variable [DecidableEq X]

theorem winner_iff_extreme (exp : AdditiveFamily s) (A : Finset X) (x : X) :
    Winner s A x ↔ x ∈ extreme (hull s) (hull s A) := by
  sorry

theorem reconstruction (exp : AdditiveFamily s) (A B : Finset X) :
    Seen s A = Seen s B ↔ ∀ x, Winner s A x ↔ Winner s B x := by
  sorry

theorem winning_generator (exp : AdditiveFamily s) (A : Finset X) :
    Seen s (extreme (hull s) (hull s A)) = Seen s A ∧
    ∀ B, Seen s B = Seen s A → extreme (hull s) (hull s A) ⊆ B := by
  sorry

end Replication

namespace Graviterra.Opening
open Finset

def totals (a b c : ℕ) : Fin 5 → ℤ :=
  ![0, (a:ℤ) - 3*b - 3*c, -(a:ℤ) + 2*b - 3*c,
    -(a:ℤ) - 3*b + 2*c, -3*(a:ℤ) + b + c]

def Generates (N : ℕ) (S : Finset (Fin 5)) : Prop :=
  ∀ a b c : ℕ, 0 < a+b+c → a+b+c ≤ N → ∀ i, ∃ j ∈ S, totals a b c i ≤ totals a b c j

def First (N : ℕ) (S : Finset (Fin 5)) : Prop :=
  Generates N S ∧ ∀ T, Generates N T → S ⊆ T

def Strict (a b c : ℕ) (i : Fin 5) : Prop :=
  ∀ j, j ≠ i → totals a b c j < totals a b c i


theorem opening_witnesses :
    Strict 1 0 0 1 ∧ Strict 0 1 0 2 ∧ Strict 0 0 1 3 ∧ Strict 1 1 1 0 ∧
    totals 1 1 1 = ![0,-5,-2,-2,-1] ∧
    ∀ i : Fin 5, i ≠ 0 → ∃ a b c : ℕ, 0 < a+b+c ∧ a+b+c ≤ 2 ∧
      0 < totals a b c i ∧ ∀ j, j ≠ 0 → j ≠ i → totals a b c j < 0 := by
  sorry

theorem opening_hidden :
    (∀ a b c : ℕ, a+b+c = 1 → 0 < totals a b c 1 ∨ 0 < totals a b c 4) ∧
    (∀ a b c : ℕ, 0 < a+b+c → a+b+c ≤ 2 →
      ∃ i : Fin 5, i ≠ 0 ∧ 0 < totals a b c i) := by
  sorry

theorem generators :
    First 1 {1,2,3} ∧ First 2 {1,2,3,4} ∧ ∀ N : ℕ, 3 ≤ N → First N univ := by
  sorry

theorem forced_three_five (S : Set (ℝ × ℝ))
    (bounds : ∀ x ∈ S, x.1 ≤ 3 ∧ x.2 ≤ 5) (sum : ∃ x ∈ S, x.1 + x.2 = 8) :
    ((3,5) : ℝ × ℝ) ∈ S := by
  sorry

end Graviterra.Opening

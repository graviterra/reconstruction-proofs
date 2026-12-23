module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma

/-! Graviterra · Simultaneous expected counts from subset tests alone.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) -/
open Finset
@[expose] public section
noncomputable section
namespace Replication.GraphMargin
open Finset
universe u v
section
variable {I : Type*} [Fintype I]

structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

end
section
variable {I J : Type*} [Fintype I] [Fintype J]
structure Legal (G : Graph I) (g : I → J → ℝ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0

end
section
variable {I : Type u} [Fintype I]
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i
end
section
variable {I : Type*} [Fintype I]
def loaded (G : Graph I) (r : I → ℕ) (f : I → ℕ) (i : I) : ℕ :=
  (1 + r i) + ∑ j, if _h : f j < f i then G.q i j * loaded G r f j else 0
termination_by f i

end

section
variable {I J : Type*} [Fintype J]

/-- Pair tests may use only the available copies of each column. -/
structure Limited (G : Graph I) (g : I → J → ℝ) (w : J → ℕ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ v : J → ℕ, (∑ j, v j) ≤ G.q i k + 1 → v ≤ w →
    (∑ j, g i j * (v j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℝ)) ≤ 0

end

section
variable {I J : Type*}
def hits [Fintype J] (g : I → J → ℝ) (w : J → ℕ) (i : I) : ℕ :=
  ∑ j, if 0 < g i j then w j else 0
end

def LimitedPricedLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (r c : I → ℕ) (g : I → J → ℝ) (w : J → ℕ), Limited G g w →
    (∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * hits g w i

theorem limited_order_lower {I J : Type*} [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (w : J → ℕ) (hg : Limited G g w)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ f : I → ℕ, Function.Injective f ∧ (∑ i, paths G f i) ≤ ∑ j, w j := by
  sorry

theorem limited_priced_lower : LimitedPricedLower.{u,v} := by
  sorry

end Replication.GraphMargin
namespace Graviterra.Delay.Prefix
theorem general_win {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : I → I → ℕ) (r : I → ℕ) (g : I → J → ℝ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ V : Finset J, V.card ≤ q i k + 1 →
       (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    let V := fun i => univ.filter fun w => 0 < g i w
    let B := fun i => univ.filter fun k => 0 < q i k
    let D := fun i => (r i : ℝ) + ∑ k ∈ B i, -(∑ w ∈ V k, g i w)
    ∃ M : I → ℕ, ∃ n : ℕ, ∃ p : (I → Fin n) → ℝ, ∃ f x : (I → Fin n) → I → ℕ,
      (∀ i, (∃ U ⊆ V i, U.card = M i ∧ D i < ∑ w ∈ U, g i w) ∧
         ∀ U ⊆ V i, U.card < M i → ∑ w ∈ U, g i w ≤ D i) ∧
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧ (∀ a, Function.Injective (f a)) ∧
      (∀ a i, x a i = (1 + r i) + ∑ k, if f a k < f a i then q k i * x a k else 0) ∧
      (∀ i, (∑ a, p a * x a i) ≤ M i ∧ M i ≤ (V i).card) ∧
      ∀ c : I → ℕ, ∃ a, p a ≠ 0 ∧
        (∑ i, c i * x a i) ≤ ∑ i, c i * M i := by
  sorry

open Replication.GraphMargin
open scoped Classical
section
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]
def Law (G : Graph I) (r : I → ℕ) (t : I → ℝ) : Prop :=
  ∃ (A : Type u) (_fa : Fintype A) (p : A → ℝ) (f : A → I → ℕ),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ a, Function.Injective (f a)) ∧
    ∀ i, (∑ a, p a * loaded G r (f a) i) ≤ t i

def P (g : I → J → ℝ) (i : I) : Finset J := univ.filter fun j => 0 < g i j

def onceThreshold (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (i : I) :=
  (r i : ℝ) + ∑ k ∈ univ.filter (fun k => 0 < G.q i k), -(∑ j ∈ P g k, g i j)

def OnceLocalBudget (G : Graph I) (g : I → J → ℝ) (r t : I → ℕ) : Prop :=
  ∀ i, (∃ U ⊆ P g i, U.card = t i ∧ onceThreshold G g r i < ∑ j ∈ U, g i j) ∧
    ∀ U ⊆ P g i, U.card < t i → ∑ j ∈ U, g i j ≤ onceThreshold G g r i

end
theorem limited_expected {I J : Type*} [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (r : I → ℕ) (w : J → ℕ)
    (leg : Limited G g w) (win : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ t : I → ℕ, OnceLocalBudget G (fun i (a : Σ j, Fin (w j)) => g i a.1) r t ∧
      Law G r (fun i => t i) ∧ ∀ i, 1 + r i ≤ t i ∧ t i ≤ hits g w i := by
  sorry

end Graviterra.Delay.Prefix

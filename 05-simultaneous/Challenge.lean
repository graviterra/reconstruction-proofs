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

/-! Graviterra · Simultaneous neighbor-prefix bounds on every finite graph.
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
end Replication.GraphMargin
namespace Graviterra.Delay.Prefix
open Replication Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]

def Law (G : Graph I) (r : I → ℕ) (t : I → ℝ) : Prop :=
  ∃ (A : Type u) (_fa : Fintype A) (p : A → ℝ) (f : A → I → ℕ),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ a, Function.Injective (f a)) ∧
    ∀ i, (∑ a, p a * loaded G r (f a) i) ≤ t i

def P (g : I → J → ℝ) (i : I) : Finset J := univ.filter fun j => 0 < g i j

def debit (g : I → J → ℝ) (i k : I) :=
  if i = k then (0:ℝ) else -(∑ j ∈ P g k, g i j)

def D (g : I → J → ℝ) (r : I → ℕ) (i : I) (S : Finset I) :=
  (r i : ℝ) + ∑ k ∈ S, debit g i k

def Budget (g : I → J → ℝ) (r : I → ℕ) (S : Finset I) (t : I → ℕ) : Prop :=
  ∀ i, (∃ U ⊆ P g i, U.card = t i ∧ D g r i S < ∑ j ∈ U, g i j) ∧
    ∀ U ⊆ P g i, U.card < t i → ∑ j ∈ U, g i j ≤ D g r i S

def Assertion (G : Graph I) : Prop :=
  ∀ (J : Type v) [Fintype J] (g : I → J → ℝ) (r : I → ℕ), Legal G g →
    (∀ i, (r i:ℝ) < ∑ j, g i j) → ∀ t, Budget g r univ t →
    Law G r (fun i => t i)

def HitLaw (G : Graph I) : Prop :=
  ∀ (J : Type v) [Fintype J] (g : I → J → ℝ) (r : I → ℕ), Legal G g →
    ∀ W : Finset J, (∀ i, (r i:ℝ) < ∑ j ∈ W, g i j) →
    Law G r (fun i => ((W.filter fun j => 0 < g i j).card : ℝ))

theorem all_graphs (G : Graph I) : Assertion.{u,v} G := by
  sorry

theorem all_hits (G : Graph I) : HitLaw.{u,v} G := by
  sorry

def threshold (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (i : I) :=
  (r i : ℝ) + ∑ k ∈ univ.filter (fun k => 0 < G.q i k), -(∑ j ∈ P g k, g i j)

def LocalBudget (G : Graph I) (g : I → J → ℝ) (r t : I → ℕ) : Prop :=
  ∀ i, (∃ U ⊆ P g i, U.card = t i ∧ threshold G g r i < ∑ j ∈ U, g i j) ∧
    ∀ U ⊆ P g i, U.card < t i → ∑ j ∈ U, g i j ≤ threshold G g r i

theorem simultaneous (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (leg : Legal G g)
    (win : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    ∃ t : I → ℕ, LocalBudget G g r t ∧ Law G r (fun i => t i) := by
  sorry

theorem arbitrary_word (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (leg : Legal G g)
    (w : J → ℕ) (win : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ t : I → ℕ, LocalBudget G (fun i (a : Σ j, Fin (w j)) => g i a.1) r t ∧
      Law G r (fun i => t i) := by
  sorry

theorem priced_neighbors (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (leg : Legal G g)
    (win : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    ∃ t : I → ℕ, LocalBudget G g r t ∧ ∀ c : I → ℕ,
      ∃ f : I → ℕ, Function.Injective f ∧
        (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * t i := by
  sorry

end Graviterra.Delay.Prefix

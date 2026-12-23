module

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

/-! Graviterra · Weighted paths, joint margins and integer delay.
Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/

open Finset
namespace Graviterra.Delay
open scoped Classical
public theorem forest_word {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : I → I → ℕ) (r : I → ℕ) (g : I → J → ℝ) (w : J → ℕ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (forest : ∀ k i, 0 < q k i → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i)
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ v : J → ℕ, (∑ j, v j) ≤ q i k + 1 →
       (∑ j, g i j * (v j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℝ)) ≤ 0)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j:ℝ)) :
    let V := fun i j => if 0 < g i j then w j else 0
    let N := fun i => ∑ j, V i j
    let B := fun i => univ.filter fun k => 0 < q i k
    let D := fun i => (r i : ℝ) + ∑ k ∈ B i, -(∑ j, g i j * (V k j:ℝ))
    ∃ M : I → ℕ, ∃ n : ℕ, ∃ P : (I → Fin n) → ℝ, ∃ f x : (I → Fin n) → I → ℕ,
      (∀ i, (∃ u : J → ℕ, (∀ j, u j ≤ V i j) ∧ (∑ j, u j) = M i ∧
          D i < ∑ j, g i j * (u j:ℝ)) ∧
        ∀ u : J → ℕ, (∀ j, u j ≤ V i j) → (∑ j, u j) < M i →
          (∑ j, g i j * (u j:ℝ)) ≤ D i) ∧
      (∀ a, 0 ≤ P a) ∧ (∑ a, P a = 1) ∧ (∀ a, Function.Injective (f a)) ∧
      (∀ a, P a ≠ 0 → ∀ i, x a i =
        (1 + r i) + ∑ k, if f a k < f a i then q k i * x a k else 0) ∧
      (∀ i, (∑ a, P a * x a i) ≤ M i ∧ M i ≤ N i) ∧
      ∀ c : I → ℕ, ∃ a, P a ≠ 0 ∧ (∑ i, c i * x a i) ≤ ∑ i, c i * N i := by
  sorry
end Graviterra.Delay

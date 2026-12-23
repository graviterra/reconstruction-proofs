module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import TetraStereo.Sun

/-!
# Sharp 3-sun example

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The earlier 3-sun proof supplies the lower bound and the construction.
We compare the explicit score restrictions and the charged activation
counts directly in the same statement.
-/

noncomputable section
open Finset Replication.GraphMargin Replication.GraphMargin.DelaySun
namespace Graviterra.Delay

public theorem sun_gap {J : Type*} [Fintype J] :
    let q : Fin 6 → Fin 6 → ℕ :=
      ![![0,0,2,2,0,0],![0,0,2,0,2,0],![2,2,0,2,2,0],
        ![2,0,2,0,2,2],![0,2,2,2,0,2],![0,0,0,2,2,0]]
    let d : Fin 6 → Fin 6 → ℕ :=
      ![![0,0,2,8,0,0],![0,0,2,0,0,0],![0,0,0,0,0,0],
        ![0,0,2,0,0,1],![0,6,2,8,0,4],![0,0,0,1,0,0]]
    let f : Fin 6 → ℕ := ![0,2,4,3,1,5]
    let X : Fin 6 → ℕ := ![11,3,1,4,21,2]
    let y : Fin 6 → ℕ := ![1,3,21,5,1,13]
    let g : Fin 6 → Fin 6 → ℝ := fun i j =>
      (if i = j then 1 else 0) - (if f j < f i then (q i j:ℝ) else (0:ℝ))
    (∀ i, X i = 1 + ∑ j, d i j) ∧ (∑ i, X i) = 42 ∧
    (∀ i j, 0 < q i j → X i ≤ X j →
      X i ≤ d i j + d j i ∧ q i j * X i ≤ (q i j + 1) * d i j + d j i) ∧
    Function.Injective f ∧ (∀ i, y i = 1 + ∑ j, if f j < f i then q i j * y j else 0) ∧
    (∑ i, y i) = 44 ∧
    (∀ i j, g i j ≤ 1) ∧ (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
    (∀ i k, i ≠ k → ∀ w : Fin 6 → ℕ, (∑ j, w j) ≤ q i k + 1 →
      (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0) ∧
    (∀ i, ∑ j, g i j * (y j:ℝ) = 1) ∧
    (∀ t : Fin 6 → J → ℝ, (∀ i j, t i j ≤ 1) →
      (∀ i k j, 0 < t i j → 0 < t k j → i = k) →
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, t i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, t k j * (w j:ℝ)) ≤ 0) →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, t i j * (w j:ℝ)) → 44 ≤ ∑ j, w j) := by
  intro q d f X y g
  have legal : Legal graph g := legal_gains (order_form graph order gap.1.1)
  have recy : ∀ i, y i = 1 + ∑ j, if f j < f i then q i j * y j else 0 := by
    simp only [sum_six]
    decide +kernel
  refine ⟨?_,?_,?_,gap.1.1,recy,?_,legal.cap,legal.single,legal.block,?_,?_⟩
  · simp only [sum_six]
    decide +kernel
  · rw [sum_six]
    decide +kernel
  · decide +kernel
  · rw [sum_six]
    decide +kernel
  · have hy (i : Fin 6) : paths graph order i = y i := by
      induction i using (measure order).wf.induction with
      | h i ih =>
        rw [paths.eq_1,recy i]
        apply congrArg (1 + ·)
        apply sum_congr rfl
        intro j _
        by_cases e : order j < order i
        · rw [dite_eq_left e,ih j e,ite_eq_left (show f j < f i from e)]
          rfl
        · rw [dite_eq_right e,ite_eq_right (show ¬f j < f i from e)]
    intro i
    have t := unrestricted.{0}.2.2.2.1 i
    simp only [hy] at t
    exact t
  · intro t cap single block w win
    exact lower t ⟨cap,single,block⟩ w win

end Graviterra.Delay

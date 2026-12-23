module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Numerical checks for weighted paths

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

open Finset
namespace Graviterra.Delay

/-- Example 2. Every order has cost thirteen, and the indicated table
wins with unit score at all three vertices. -/
public theorem triangle_thirteen :
    let g : Fin 3 → Fin 3 → ℝ := ![![1,0,0],![-2,1,0],![-2,-2,1]]
    let w : Fin 3 → ℕ := ![1,3,9]
    (∀ i j, g i j ≤ 1) ∧
    (∀ i k, i ≠ k → ∀ v : Fin 3 → ℕ, (∑ j, v j) ≤ 3 →
        (∑ j, g i j * (v j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j : ℝ)) ≤ 0) ∧
    (∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
    (∑ j, w j) = 13 ∧
    ∀ f x : Fin 3 → ℕ, Function.Injective f →
      (∀ i, x i = 1 + ∑ j, if f j < f i then 2 * x j else 0) → ∑ i, x i = 13 := by
  intro g w
  refine ⟨?_,?_,?_,by decide +kernel,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [g]
  · intro i k ne v len
    have a := Nat.cast_nonneg (α := ℝ) (v 0)
    have b := Nat.cast_nonneg (α := ℝ) (v 1)
    have c := Nat.cast_nonneg (α := ℝ) (v 2)
    have two (i j : Fin 3) (ne : i ≠ j) (h : (0:ℝ) < v i) :
        (v j:ℝ) ≤ 2 * v i := by
      have hv : 0 < v i := Nat.cast_pos.mp h
      have iv : v j ≤ 2 * v i := by
        have cl : (∑ a ∈ ({i,j} : Finset (Fin 3)), v a) ≤ 3 :=
          le_trans (sum_le_sum_of_subset (subset_univ _)) len
        rw [sum_insert (by simp [ne]),sum_singleton] at cl
        omega
      exact_mod_cast iv
    fin_cases i <;> fin_cases k <;> first | exact (ne rfl).elim |
      norm_num [g,Fin.sum_univ_succ]
    all_goals
      by_contra! h
      try have ne0 : v 0 ≠ 0 := by first | exact h.1 | exact h.2
          have pp : (0:ℝ) < v 0 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ne0)
      first
      | linarith [two 0 1 (by decide) (by linarith)]
      | linarith [two 0 2 (by decide) (by linarith)]
      | linarith [two 1 2 (by decide) (by linarith)]
  · intro i
    fin_cases i <;> norm_num [g,w,Fin.sum_univ_succ]
  intro f x inj law
  have a := law 0
  have b := law 1
  have c := law 2
  have i : f 0 ≠ f 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (inj h)
  have j : f 0 ≠ f 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (inj h)
  have k : f 1 ≠ f 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (inj h)
  norm_num [Fin.sum_univ_succ] at a b c ⊢
  split_ifs at a b c <;> omega

/-- Using a common uniform coordinate on the open unit interval
makes the three specified arrow orientations positively correlated. -/
public theorem common_threshold :
    let R := Set.Ioo (0:ℝ) (3/4)
    let L := Set.Ioo (1/4:ℝ) 1
    let prob := fun s : Set ℝ => (MeasureTheory.volume s).toReal
    prob R = 3/4 ∧ prob L = 3/4 ∧
    R ∩ L ∩ R = Set.Ioo (1/4:ℝ) (3/4) ∧
    prob (R ∩ L ∩ R) = 1/2 ∧ prob R * prob L * prob R < prob (R ∩ L ∩ R) := by
  intro R L prob
  have eq : R ∩ L ∩ R = Set.Ioo (1/4:ℝ) (3/4) := by
    ext x
    simp only [R,L,Set.mem_inter_iff,Set.mem_Ioo]
    constructor
    · exact fun h => ⟨h.1.2.1,h.2.2⟩
    rintro ⟨h,t⟩
    exact ⟨⟨⟨by linarith,t⟩,⟨h,by linarith⟩⟩,⟨by linarith,t⟩⟩
  rw [eq]
  norm_num [R,L,prob,Real.volume_Ioo]

end Graviterra.Delay

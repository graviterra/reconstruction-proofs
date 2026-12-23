module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# An obstruction to simultaneous integer splits

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Proposition 14 of *Weighted paths, joint margins and integer delay*.
Vertices are ordered C,A,B and columns h,ℓ,a,b. We give the score
table, winning word and two explicit orders in the statement.
-/

open Finset
namespace Graviterra.Delay

public theorem no_split :
    let q : Fin 3 → Fin 3 → ℕ := ![![0,4,1],![4,0,0],![1,0,0]]
    let g : Fin 3 → Fin 4 → ℝ := ![![1,1/16,-1/4,-1/16],![-3,0,1,0],![-1,0,0,1]]
    let w : Fin 4 → ℕ := ![1,3,4,2]
    let N : Fin 3 → ℕ := ![4,4,2]
    let count (f x : Fin 3 → ℕ) := Function.Injective f ∧
      ∀ i, x i = 1 + ∑ j, if f j < f i then q i j * x j else 0
    let x : Fin 3 → ℕ := ![1,5,2]
    let y : Fin 3 → ℕ := ![6,1,1]
    (∀ i j, g i j ≤ 1) ∧
    (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
    (∀ i k, i ≠ k → ∀ v : Fin 4 → ℕ, (∑ j, v j) ≤ q i k + 1 →
        (∑ j, g i j * (v j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j : ℝ)) ≤ 0) ∧
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧
    (∀ i, (∑ j, if 0 < g i j then w j else 0) = N i) ∧
    count ![0,1,2] x ∧ count ![2,0,1] y ∧
    (∀ i, 3 * x i + y i ≤ 4 * N i) ∧
    ¬ ∃ d : Fin 3 → Fin 3 → ℕ,
      let X (i : Fin 3) := 1 + ∑ j, d i j
      (∀ i, d i i = 0) ∧ (∀ i, X i ≤ N i) ∧
      ∀ i j, i ≠ j → q i j ≤ d i j / (X j - d j i) + d j i / (X i - d i j) := by
  intro q g w N count x y
  have cA (h l a b : ℕ) (len : h + (l + (a + b)) ≤ 5) :
      (h:ℝ) + (1/16 * l + (-(1/4 * a) + -(1/16 * b))) ≤ 0 ∨
      (a:ℝ) ≤ 3*h := by
    by_cases e : a ≤ 3*h
    · right
      have ee : (a : ℝ) ≤ 3*h := by exact_mod_cast e
      linarith
    left
    have e' : 16*h + l ≤ 4*a + b := by omega
    have ee : 16*(h:ℝ) + l ≤ 4*a + b := by exact_mod_cast e'
    linarith
  have cB (h l a b : ℕ) (len : h + (l + (a + b)) ≤ 2) :
      (h:ℝ) + (1/16 * l + (-(1/4 * a) + -(1/16 * b))) ≤ 0 ∨
      b ≤ h := by
    by_cases e : b ≤ h
    · right
      exact e
    left
    have e' : 16*h + l ≤ 4*a + b := by omega
    have ee : 16*(h:ℝ) + l ≤ 4*a + b := by exact_mod_cast e'
    linarith
  have aB (h l a b : ℕ) (len : h + (l + (a + b)) ≤ 1) :
      (a:ℝ) ≤ 3*h ∨ b ≤ h := by
    rcases (show a = 0 ∨ b = 0 by omega) with e | e
    · left
      rw [e, Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) h]
    · right
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [g]
  · intro i k j
    fin_cases i <;> fin_cases k <;> fin_cases j <;> norm_num [g]
  · intro i k ne v len
    fin_cases i <;> fin_cases k <;> first | exact (ne rfl).elim | norm_num [g,q,Fin.sum_univ_succ] at len ⊢
    · exact cA _ _ _ _ len
    · exact cB _ _ _ _ len
    · exact (cA _ _ _ _ len).symm
    · exact aB _ _ _ _ len
    · exact (cB _ _ _ _ len).symm
    · exact (aB _ _ _ _ len).symm
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,g,w]
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ,g,w,N]
  · unfold count Function.Injective
    decide +kernel
  · unfold count Function.Injective
    decide +kernel
  · decide +kernel
  · rintro ⟨d, diag, budget, edge⟩
    have C := budget 0
    have A := budget 1
    have B := budget 2
    have ca := edge 0 1 (by decide)
    have cb := edge 0 2 (by decide)
    norm_num [Fin.sum_univ_succ,diag,N,q] at C A B ca cb
    have e1 : 4 ≤ d 0 1 + d 1 0 / (1 + d 0 2) := by
      have den : 1 + (d 0 1 + d 0 2) - d 0 1 = 1 + d 0 2 := by omega
      rw [den] at ca
      exact ca.trans (Nat.add_le_add_right (Nat.div_le_self _ _) _)
    have e2 : 1 ≤ d 0 2 + d 2 0 / (1 + d 0 1) := by
      have den : 1 + (d 0 1 + d 0 2) - d 0 2 = 1 + d 0 1 := by omega
      rw [den] at cb
      exact cb.trans (Nat.add_le_add_right (Nat.div_le_self _ _) _)
    have pos : 1 ≤ d 0 1 := by
      have := Nat.div_le_self (d 1 0) (1 + d 0 2)
      omega
    have low : d 2 0 / (1 + d 0 1) < 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have high : d 1 0 / (1 + d 0 2) < 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega

#print axioms no_split
end Graviterra.Delay

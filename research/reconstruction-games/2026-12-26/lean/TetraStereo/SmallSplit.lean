module
public import TetraStereo.SmallDouble

@[expose] public section
/-!
# Graviterra · Splitting the absorbing diagonal position

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A row operation with first row (m,−1,…,−1)/2 changes just the
upper left absorption probability to 1/2. Splitting the special
action on each side and absorbing exactly at the two cross pairs
then gives the fully diagonal continuation mask.
-/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Game Graviterra.Construction
variable {n : ℕ} {α : ℝ}

def mixHead (B : Mat n ℚ) (j : Fin (n+1)) : ℚ :=
  (n+1 : ℚ) * B 0 j - ∑ i : Fin n, if i.succ = j then 0 else B i.succ j

def splitHead (B : Mat n ℚ) (j : Fin (n+2)) : ℚ :=
  Fin.cases (mixHead B 0) (fun k => if k = 0 then mixHead B 0 else mixHead B k / 2) j

def splitTable (B : Mat n ℚ) : Game (Fin (n+2)) (Fin (n+2)) where
  loop i j := i = j
  reward i j := Fin.cases (splitHead B j) (fun k =>
    if k = 0 then splitHead B j else Fin.cases (B k 0) (B k) j) i

def mixGap (B : Mat n ℚ) (α : ℝ) (j : Fin (n+1)) : ℝ :=
  (n+1 : ℝ) * (minimal B).gap α 0 j - ∑ i : Fin n, (minimal B).gap α i.succ j

theorem head_zero (B : Mat n ℚ) :
    mixGap B α 0 = (mixHead B 0 : ℝ) - α := by
  simp [mixGap,mixHead,Game.gap,minimal,sum_sub_distrib]
  ring

theorem head_tail (B : Mat n ℚ) (j : Fin n) :
    mixGap B α j.succ = (mixHead B j.succ : ℝ) - 2 * α := by
  have ht : ∀ i : Fin n, (minimal B).gap α i.succ j.succ =
      (if i = j then 0 else (B i.succ j.succ : ℝ)) - α + (if i = j then α else 0) := by
    intro i
    by_cases e : i = j <;> simp [Game.gap,minimal,e]
  simp only [mixGap,ht,sum_add_distrib,sum_sub_distrib]
  simp [mixHead,Game.gap,minimal,apply_ite,(Fin.succ_ne_zero _).symm]
  ring

theorem split_col_zero (B : Mat n ℚ) (x : Vec n ℝ) (t : ℝ)
    (ht : (n+1 : ℝ) * t = x 0) (j : Fin (n+1))
    (hx : (minimal B).rowEqual x α) :
    t * mixGap B α j + ∑ i : Fin n,
      (x i.succ + t) * (minimal B).gap α i.succ j = 0 := by
  have eq := hx.2.2 j
  rw [Fin.sum_univ_succ] at eq
  simp only [mixGap,mul_sub,add_mul,sum_add_distrib,← mul_sum]
  rw [← ht] at eq
  linear_combination eq

theorem split_row_zero (B : Mat n ℚ) (y : Vec n ℝ)
    (hy : (minimal B).colEqual y α) :
    ∑ j, y j * mixGap B α j = 0 := by
  simp only [mixGap,mul_sub,mul_left_comm (y _) ((n:ℝ)+1),sum_sub_distrib,
    ← mul_sum,hy.2.2,mul_zero]
  simp only [mul_sum]
  rw [sum_comm]
  simp only [hy.2.2,sum_const_zero,sub_zero]

def splitLaw (t : ℝ) (f : Fin n → ℝ) : Fin (n+2) → ℝ :=
  Fin.cons t (Fin.cons t f)

theorem split_gap (B : Mat n ℚ) (i : Fin n) :
    (splitTable B).gap α i.succ.succ 0 = (minimal B).gap α i.succ 0 ∧
    ∀ j : Fin (n+1), (splitTable B).gap α i.succ.succ j.succ =
        (minimal B).gap α i.succ j := by
  simp [splitTable,gap,minimal]
  intro j
  by_cases h : i.succ = j
  · simp [← h]
  · simp [h]

theorem split_heads (B : Mat n ℚ) (t : ℝ) (j : Fin (n+2)) :
    t * (splitTable B).gap α 0 j + t * (splitTable B).gap α (Fin.succ 0) j =
      t * mixGap B α (Fin.cases 0 id j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [gap, splitTable, splitHead, Fin.cases_succ,Fin.cases_zero, head_zero]
    simp
  · refine Fin.cases ?_ (fun i => ?_) k
    · simp only [gap, splitTable, splitHead, Fin.cases_succ,Fin.cases_zero, id_eq, head_zero]
      simp
    · simp only [gap, splitTable, splitHead, Fin.cases_succ,Fin.cases_zero,Fin.succ_inj,
        (Fin.succ_ne_zero _).symm, id_eq, head_tail]
      simp
      ring

end Graviterra.Absorption.Small

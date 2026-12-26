module
public import TetraStereo.ClosureRounds

@[expose] public section
/-! Graviterra · ONE §5 ordered groups at either reciprocal threshold. -/
noncomputable section
namespace Graviterra.Capped.Row
open Peel Finset Filter Topology
open scoped Classical


/-- At false the diagonal wins. At true all off-diagonal cells win. -/
abbrev Label (h k : ℕ) := Fin h × Fin (k+1)

variable {h k : ℕ} {b : Bool} {r : ℝ}

def rate (k : ℕ) (b : Bool) : ℝ := if b then k else 1/k

def win (b : Bool) (i j : Fin (k+1)) := if b then i ≠ j else i = j

def P (b : Bool) (j : Label h k) :=
  {i : Label h k | i.1 = j.1 ∧ win b i.2 j.2}

def N (b : Bool) (j : Label h k) :=
  {i : Label h k | i.1 < j.1 ∨ (i.1 = j.1 ∧ ¬win b i.2 j.2)}

theorem separate (b : Bool) (j : Label h k) : Disjoint (P b j) (N b j) := by
  refine Set.disjoint_left.mpr ?_
  rintro i ⟨eq,w⟩ (lt|⟨_,nw⟩)
  · exact lt.ne eq
  · exact nw w

theorem rate_pos (hk : 0 < k) (b : Bool) : 0 < rate k b := by
  unfold rate
  split <;> positivity

theorem bound (hk : 0 < k) (b : Bool) :
    max (rate k b) (1/rate k b) = k := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have le := (one_div_le_one_div_of_le one_pos hk1).trans (by norm_num : (1:ℝ)/1 ≤ 1)
  cases b <;> simp [rate] <;> simpa only [one_div] using le.trans hk1

theorem size (hk : 0 < k) (b : Bool) (h : ℕ) :
    (h:ℝ)*(1 + max (rate k b) (1/rate k b)) = Fintype.card (Label h k) := by
  rw [bound hk]
  simp [Label,add_comm]

theorem gap_later (b : Bool) {i j : Label h k} (lt : i.1 < j.1) :
    rowGap (P b) (N b) r i j = -r := by simp [rowGap,P,N,lt,lt.ne]
theorem gap_earlier (b : Bool) {i j : Label h k} (lt : j.1 < i.1) :
    rowGap (P b) (N b) r i j = 0 := by simp [rowGap,P,N,lt.not_gt,lt.ne']
theorem gap_group (b : Bool) (g : Fin h) (i j : Fin (k+1)) :
    rowGap (P b) (N b) r (g,i) (g,j) =
      if b then 1 - (if i = j then (1+r) else 0)
      else (if i = j then (1+r) else 0) - r := by
  cases b <;> by_cases e : i = j <;> simp [rowGap,P,N,win,e]

theorem active_group (b : Bool) (g : Fin h) (i j : Fin (k+1)) :
    active (P b) (N b) (g,i) (g,j) := by simp [P,N,active]; exact em _

theorem balance (hk : 0 < k) (b : Bool) (g : Fin h) (j : Fin (k+1)) :
    (∑ i, rowGap (P b) (N b) (rate k b) (g,i) (g,j)) = 0 := by
  have nk : (k:ℝ) ≠ 0 := by positivity
  cases b <;> simp [gap_group,rate,sum_sub_distrib] <;> field_simp <;> ring

theorem row_balance (hk : 0 < k) (b : Bool) (g : Fin h) (i : Fin (k+1)) :
    (∑ j, rowGap (P b) (N b) (rate k b) (g,i) (g,j)) = 0 := by
  rw [←balance hk b g i]
  apply sum_congr rfl
  intro j _
  simp only [gap_group,eq_comm (a:=i) (b:=j)]

end Graviterra.Capped.Row

module
public import TetraStereo.RowBlocks

@[expose] public section
/-! Graviterra · An exact computation of every charged layer. -/
noncomputable section
namespace Graviterra.Capped.Row
open Peel Finset Filter Topology
open scoped Classical


variable {h k : ℕ} {b : Bool} {g : Fin h}

def suffix (h k a : ℕ) := {i : Label h k | a ≤ i.1.val}

theorem column (hk : 0 < k) (b : Bool) (g : Fin h) (j : Label h k) :
    (∑ i, rowGap (P b) (N b) (rate k b) (g,i) j) =
      if g < j.1 then -((k:ℝ)+1)*rate k b else 0 := by
  obtain ⟨f,j⟩ := j
  rcases lt_trichotomy g f with lt|rfl|gt
  · have e (a) : rowGap (P b) (N b) (rate k b) (g,a) (f,j) = -rate k b :=
      gap_later b lt
    simp [e,lt];ring
  · simpa using balance hk b g j
  · have e (a) : rowGap (P b) (N b) (rate k b) (g,a) (f,j) = 0 :=
      gap_earlier b gt
    simp [e,gt.not_gt]

theorem neutral (hk : 0 < k) {S : Set (Label h k)} {x : Label h k → ℝ}
    (inc : ∀ i, (g,i) ∈ S) (ok : OK (P b) (N b) (rate k b) S x) :
    (∀ i, score (P b) (N b) (rate k b) x (g,i) = 0) ∧
    (∀ j, g < j.1 → x j = 0) := by
  let A := score (P b) (N b) (rate k b) x
  let D := fun j : Label h k => if g < j.1 then -((k:ℝ)+1)*rate k b else 0
  have eq : (∑ i, A (g,i)) = ∑ j, x j * D j := by
    unfold A score
    rw [sum_comm]
    simp only [← mul_sum,column hk,D]
  have ha (i) : 0 ≤ A (g,i) := ok.2 _ (inc i)
  have hd (j) : x j * D j ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (ok.1 j)
    unfold D
    split
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (rate_pos hk _).le
    · exact le_rfl
  have z : (∑ i, A (g,i)) = 0 := le_antisymm
    (eq.le.trans <| sum_nonpos fun j _ => hd j) (sum_nonneg fun i _ => ha i)
  refine ⟨fun i => (sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp z i (mem_univ _),?_⟩
  intro j hj
  have hh := (sum_eq_zero_iff_of_nonpos fun j _ => hd j).mp
    (eq.symm.trans z) j (mem_univ _)
  have neg : D j < 0 := by
    simp only [D,hj,↓reduceIte]
    exact mul_neg_of_neg_of_pos (by linarith) (rate_pos hk _)
  exact (mul_eq_zero.mp hh).resolve_right neg.ne

theorem no_free (hk : 0 < k) (b : Bool) (h a : ℕ) :
    blocked (P b) (N b) (rate k b) (suffix h k a) = suffix h k a := by
  ext i
  refine ⟨fun h => h.1,fun hi => ⟨hi,?_⟩⟩
  intro x ok
  exact ((neutral hk (g:=i.1) (fun _ => hi) ok).1 i.2).le

def uniform (k : ℕ) (g : Fin h) (j : Label h k) : ℝ := if g = j.1 then 1 else 0

theorem admissible (hk : 0 < k) (b : Bool) (g : Fin h) :
    OK (P b) (N b) (rate k b) (suffix h k g.val) (uniform k g) := by
  refine ⟨fun j => by simp [uniform];split <;> norm_num,?_⟩
  rintro ⟨f,i⟩ gf
  have e : score (P b) (N b) (rate k b) (uniform k g) (f,i) =
      ∑ j, rowGap (P b) (N b) (rate k b) (f,i) (g,j) := by
    rw [score,Fintype.sum_prod_type,sum_eq_single g]
    · simp [uniform]
    · intro u _ ne
      simp [uniform,Ne.symm ne]
    · simp
  rw [e]
  change g ≤ f at gf
  rcases gf.eq_or_lt with rfl|lt
  · exact (row_balance hk b g i).ge
  · exact sum_nonneg fun _ _ => (gap_earlier b lt).ge

theorem charged_group (hk : 0 < k) (b : Bool) (g : Fin h) :
    charged (P b) (N b) (rate k b) (suffix h k g.val) =
      {i : Label h k | i.1 = g} := by
  ext i
  constructor
  · rintro ⟨gi,x,ok,j,hj,hij⟩
    have gj : j.1 ≤ g := le_of_not_gt fun lt => hj.ne'
      ((neutral hk (g:=g) (fun _ => Nat.le_refl _) ok).2 j lt)
    have ij : i.1 ≤ j.1 := by
      rcases hij with ⟨e,_⟩|lt|⟨e,_⟩
      · exact e.le
      · exact lt.le
      · exact e.le
    exact (ij.trans gj).antisymm gi
  · rintro (e : i.1 = g)
    subst g
    exact ⟨Nat.le_refl _,uniform k i.1,admissible hk b i.1,i,by simp [uniform],
      active_group b i.1 i.2 i.2⟩

end Graviterra.Capped.Row

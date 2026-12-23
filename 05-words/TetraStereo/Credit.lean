module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Response boxes and local credits for weighted paths

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each permutation of the neighbors prescribes an individual response box.
The integer prefix inequality supplies an explicit point in that box.
Given a convex combination of compatible responses at a fixed point,
the local credit inequalities follow by telescoping, including all ties.
Tightening the responses with the integer part yields strict growth of
the local budget along successive arrows.
-/

noncomputable section
open Finset
namespace Graviterra.Delay
namespace Credit

def share (a b : ℕ) : ℝ :=
  if 0 < a + b then a / ((a:ℝ) + b) else 1 / 2

lemma pos (a b : ℕ) : 0 ≤ share a b := by
  unfold share
  split
  · exact div_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact div_nonneg zero_le_one zero_le_two

lemma complement (a b : ℕ) : share a b + share b a = 1 := by
  unfold share
  rw [Nat.add_comm b a]
  split
  next h =>
    rw [add_comm (b:ℝ) a,←add_div,div_self]
    exact (show (0:ℝ) < a + b by exact_mod_cast h).ne'
  next => ring

lemma allowance {q a b : ℕ} (h : q ≤ a + b) : (q:ℝ) * share a b ≤ a := by
  unfold share
  split
  next hab =>
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show (0:ℝ) < a + b by exact_mod_cast hab)).mpr
    rw [mul_comm (q:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _)
  next hab =>
    have z : q = 0 := by omega
    rw [z,Nat.cast_zero,zero_mul]
    exact Nat.cast_nonneg _

variable {I : Type*} [Fintype I] [DecidableEq I]
def earlier (r : I → ℕ) (i : I) : Finset I := univ.filter fun j => r j < r i

def delta (f : Finset I → ℕ) (r : I → ℕ) (i : I) : ℕ :=
  f (insert i (earlier r i)) - f (earlier r i)

lemma segment (f : Finset I → ℕ) (r : I → ℕ) (inj : Function.Injective r)
    (mono : Monotone f) (U : Finset I)
    (down : ∀ i ∈ U, earlier r i ⊆ U) :
    f ∅ + ∑ j ∈ U, delta f r j = f U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with emp|ne
    · simp [emp]
    obtain ⟨i,hi,mx⟩ := exists_max_image U r ne
    have id : earlier r i = U.erase i := by
      ext j
      constructor
      · intro h
        exact mem_erase.mpr ⟨fun e => by
          have hj := (mem_filter.mp h).2
          exact hj.ne (congrArg r e), down i hi h⟩
      · intro h
        obtain ⟨hn,hj⟩ := mem_erase.mp h
        exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (mx j hj) (fun e => hn (inj e))⟩
    have smaller : ∀ j ∈ U.erase i, earlier r j ⊆ U.erase i := by
      intro j hj k hk
      have h := (mem_erase.mp hj).2
      refine mem_erase.mpr ⟨?_,down _ h hk⟩
      intro e
      exact (mx j h).not_gt (e ▸ (mem_filter.mp hk).2)
    rw [← add_sum_erase _ _ hi,add_left_comm,ih _ (erase_ssubset hi) smaller,
      delta,id,insert_erase hi,Nat.sub_add_cancel (mono (erase_subset _ _))]

end Credit
open Credit

/-- Tight boxes are simultaneously nonempty at every collection of local orders. -/
public theorem response_box {I : Type*} [DecidableEq I]
    (q : I → I → ℕ) (F : I → Finset I → ℕ) (S : I → I → Finset I)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (out : ∀ i j, j ∉ S i j)
    (floors : ∀ i j, i ≠ j → ∀ U V : Finset I, j ∉ U → i ∉ V →
      q i j ≤ (F i (insert j U) - F i U) / F j V + (F j (insert i V) - F j V) / F i U) :
    ∃ p : I → I → ℝ, (∀ i j, 0 ≤ p i j) ∧ (∀ i j, p i j + p j i = 1) ∧
      ∀ i j, q i j * p i j ≤
        (((F j (insert i (S j i)) - F j (S j i)) / F i (S i j) : ℕ) : ℝ) := by
  let c := fun i j => (F j (insert i (S j i)) - F j (S j i)) / F i (S i j)
  refine ⟨fun i j => share (c i j) (c j i),fun i j => pos _ _,
    fun i j => complement _ _,fun i j => allowance ?_⟩
  by_cases h : i = j
  · rw [h,diag]
    exact Nat.zero_le _
  rw [symm i j]
  exact floors j i (Ne.symm h) _ _ (out j i) (out i j)

/-- The conditional and unconditional local inequalities and strict
budget growth on realizable two-step arrows. Fixing the point in the
convex hull of the response boxes is an explicit hypothesis. -/
public theorem fixed_credit {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
    (q : I → I → ℕ) (F : I → Finset I → ℕ)
    (positive : ∀ i U, 0 < F i U) (mono : ∀ i, Monotone (F i))
    (p : I → I → ℝ) (opposite : ∀ i j, p i j + p j i = 1)
    (m : Z → ℝ) (r : Z → I → I → ℕ) (d : Z → I → I → ℝ)
    (nm : ∀ z, 0 ≤ m z) (mass : ∑ z, m z = 1)
    (inj : ∀ z i, Function.Injective (r z i))
    (compat : ∀ z i j k, r z i j < r z i k → p k i ≤ p j i)
    (fixed : ∀ i j, ∑ z, m z * d z i j = p i j) :
    let S := fun z i j => univ.filter fun k => r z i k < r z i j
    let H := fun i j => univ.filter fun k => 1 - p i j < p k i
    let A := fun i j => F i (H i j)
    (∀ z i j, (q i j:ℝ) * d z i j ≤
      (((F j (insert i (S z j i)) - F j (S z j i)) / F i (S z i j) : ℕ) : ℝ)) →
    ((∀ i j, (F i ∅:ℝ) + (∑ k, if 1 - p i j < p k i
      then (q k i:ℝ) * (p k i * A k i) else 0) ≤ A i j) ∧
     (∀ i, (F i ∅:ℝ) + (∑ k, (q k i:ℝ) * (p k i * A k i)) ≤ F i univ) ∧
     (∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j)) := by
  intro S H A tight
  let D := fun z i j => delta (F i) (r z i) j
  have down (z : Z) (i j k : I) (hk : k ∈ H i j) : S z i k ⊆ H i j := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hk).2
      (compat z i u k (mem_filter.mp hu).2)⟩
  have sub (z : Z) (i j : I) : H i j ⊆ S z i j := by
    intro k hk
    have v : p j i < p k i := by linarith [(mem_filter.mp hk).2, opposite i j]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases lt_trichotomy (r z i k) (r z i j) with h|h|h
    · exact h
    · exact (v.ne (congrArg (fun u => p u i) (inj z i h.symm))).elim
    · exact (v.not_ge (compat z i j k h)).elim
  have cmp (z : Z) (i j : I) :
      (q i j:ℝ) * (d z i j * A i j) ≤ D z j i := by
    have da : A i j ≤ F i (S z i j) := mono i (sub z i j)
    have div := Nat.div_mul_le_self (D z j i) (F i (S z i j))
    calc
      _ = (q i j:ℝ) * d z i j * A i j := (mul_assoc _ _ _).symm
      _ ≤ (((D z j i / F i (S z i j) : ℕ) : ℝ)) * F i (S z i j) :=
        mul_le_mul (tight z i j) (Nat.cast_le.mpr da) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast div
  have seg (i : I) (U : Finset I) (init : ∀ z k, k ∈ U → S z i k ⊆ U) :
      (F i ∅:ℝ) + (∑ k ∈ U, (q k i:ℝ) * (p k i * A k i)) ≤ F i U := by
    have each (z : Z) :
        (F i ∅:ℝ) + (∑ k ∈ U, (q k i:ℝ) * (d z k i * A k i)) ≤ F i U := by
      have tel : F i ∅ + ∑ k ∈ U, D z i k = F i U :=
        segment _ _ (inj z i) (mono i) U (init z)
      refine le_trans (add_le_add_right (sum_le_sum (fun k _ => cmp z k i)) _) ?_
      exact_mod_cast tel.le
    calc
      _ = ∑ z, m z * ((F i ∅:ℝ) + ∑ k ∈ U, (q k i:ℝ) * (d z k i * A k i)) := by
        simp only [mul_add,mul_sum,sum_add_distrib]
        rw [←sum_mul,mass,one_mul,sum_comm (s := (univ : Finset Z))]
        congr 1
        exact sum_congr rfl (fun k _ => by
          rw [← fixed k i,sum_mul,mul_sum]
          exact sum_congr rfl (fun z _ => by ring))
      _ ≤ ∑ z, m z * (F i U:ℝ) :=
        sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (each z) (nm z))
      _ = _ := by rw [←sum_mul,mass,one_mul]
  refine ⟨fun i j => ?_,fun i => seg i _ (fun _ _ _ => subset_univ _),?_⟩
  · simpa only [H,A,sum_filter] using seg i (H i j) (fun z => down z i j)
  intro k i j qk pk h
  obtain ⟨z,hd⟩ : ∃ z, 0 < d z k i := by
    by_contra! c
    have hh : ∑ z, m z * d z k i ≤ 0 :=
      sum_nonpos (fun z _ => mul_nonpos_of_nonneg_of_nonpos (nm z) (c z))
    rw [fixed] at hh
    exact pk.not_ge hh
  have Q : 0 < (q k i:ℝ) := Nat.cast_pos.mpr qk
  have step : 0 < D z i k / F k (S z k i) := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    exact lt_of_lt_of_le (mul_pos Q hd) (tight z k i)
  have deltaLow : F k (S z k i) ≤ D z i k := Nat.le_of_not_lt (fun hh =>
    step.ne' (Nat.div_eq_of_lt hh))
  have hD : F k (S z k i) ≤ F i (insert k (S z i k)) - F i (S z i k) := deltaLow
  have hu : k ∈ H i j := mem_filter.mpr ⟨mem_univ _,h⟩
  have hi := mono i (insert_subset hu (down z i j k hu))
  have lo : A k i ≤ F k (S z k i) := mono k (sub z k i)
  change A k i < F i (H i j)
  have := positive i (S z i k)
  have := positive k (S z k i)
  omega


/-- Every realization of nested incoming events with the strict-growth
property extends to a linear order. The thresholds are local to each
vertex, with no independence assumption. -/
public theorem nested_order {I : Type*} [Fintype I]
    (q A : I → I → ℕ) (p : I → I → ℝ) (u : I → ℝ)
    (R : I → I → Prop) (positive : ∀ i j, 0 < A i j)
    (opposite : ∀ i j, p i j + p j i = 1)
    (growth : ∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j)
    (nu : ∀ i, 0 ≤ u i)
    (nested : ∀ i j, R i j → 0 < q i j ∧ u j < p i j ∧ p j i ≤ u i) :
    ∃ r : I → ℕ, Function.Injective r ∧ ∀ i j, R i j → r i < r j := by
  classical
  let f : I → ℕ := fun i => (univ.filter fun k => R k i).sup fun k => A k i
  have step (i j : I) (h : R i j) : f i < f j := by
    have lower : A i j ≤ f j := le_sup (f := fun k => A k j) (mem_filter.mpr ⟨mem_univ _,h⟩)
    refine lt_of_lt_of_le ((Finset.sup_lt_iff (positive i j)).mpr ?_) lower
    intro k hk
    obtain ⟨qk,pk,_⟩ := nested _ _ (mem_filter.mp hk).2
    exact growth k i j qk ((nu i).trans_lt pk)
      (by linarith [(nested i j h).2.2,opposite i j])
  let e := Fintype.equivFin I
  let r := fun i => f i * Fintype.card I + (e i).val
  have lt (i j : I) (h : f i < f j) : r i < r j := by
    have cl := Nat.mul_le_mul_right (Fintype.card I) h
    rw [Nat.succ_mul] at cl
    unfold r
    have := (e i).isLt
    omega
  refine ⟨r,?_,fun i j h => lt _ _ (step i j h)⟩
  intro i j h
  rcases lt_trichotomy (f i) (f j) with l|l|l
  · exact ((lt i j l).ne h).elim
  · unfold r at h
    rw [l] at h
    exact e.injective (Fin.ext (Nat.add_left_cancel h))
  · exact ((lt j i l).ne h.symm).elim

end Graviterra.Delay

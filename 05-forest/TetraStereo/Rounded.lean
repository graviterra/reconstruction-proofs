module
public import TetraStereo.CutComplete
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Graviterra · The stronger rounded-demand certificate
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]


/-- The row constant a may be the sum of the h−1 largest positive gains or
any upper bound on sums from fewer than h positive entries. Counts u are
encoded by the cardinalities of U. -/
def Rounded (G : Graph I) (g : I → J → ℝ) (r t : I → ℕ) (S : Finset I) (M : I → ℝ) : Prop :=
  let h j := ⌈costs G r S M j⌉₊
  ∃ (U : ↥(Sᶜ) → Finset J) (a : ↥(Sᶜ) → ℝ),
    (∀ j, U j ⊆ P g j) ∧ (∀ j, (U j).card ≤ t j) ∧
    (∀ j : ↥(Sᶜ), ∀ V ⊆ P g j, V.card < h j → ∑ w ∈ V, g j w ≤ a j) ∧
    ∀ j, a j + (∑ k ∈ univ.erase j, -(∑ w ∈ U k, g j w)) < ∑ w ∈ U j, g j w

theorem rounded_test {G : Graph I} {g : I → J → ℝ} {r t : I → ℕ}
    {S : Finset I} {M : I → ℝ}
    (leg : Legal G g) (left : Law (induced G S) (onSet S r) (onSet S M))
    (fit : ∀ i ∈ S, M i ≤ t i) (right : Assertion.{u,v} (induced G Sᶜ))
    (check : Rounded G g r t S M) : Law G r (fun i => t i) := by
  let h (j : I) := ⌈costs G r S M j⌉₊
  obtain ⟨U,a,sub,cnt,small,large⟩ := check
  have pos (j : I) : 0 < h j := by
    obtain ⟨A,inst,p,f,np,_,_,bound⟩ := left
    have nn (i) (hi : i ∈ S) : 0 ≤ M i :=
      le_trans (sum_nonneg fun k _ => mul_nonneg (np k) (Nat.cast_nonneg _)) (bound ⟨i,hi⟩)
    exact Nat.ceil_pos.mpr (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _))
      (sum_nonneg fun i hi => mul_nonneg (Nat.cast_nonneg _) (nn i hi)))
  have R := clipped (restrict leg Sᶜ) right (onSet Sᶜ h) U a
    (fun j => pos j) sub small large
  have glued := assembled G r S M (fun i => t i) (fun j => h j - 1) 1 zero_le_one left
    (R.mono fun j => Nat.cast_le.mpr (cnt j)) (fun j _ => by
      rw [one_mul,Nat.cast_sub (pos j),Nat.cast_one,add_sub_cancel]
      exact Nat.le_ceil _)
  refine glued.mono fun i => ?_
  unfold capAt
  split
  · exact fit _ (by assumption)
  exact (one_mul _).le

theorem successful_cut_rounded {G : Graph I} {g : I → J → ℝ} {r H t : I → ℕ}
    {S : Finset I} {M : I → ℝ} (leg : Legal G g) (h : Budget g r S H)
    (full : Budget g r univ t) (test : ∀ j ∉ S, costs G r S M j ≤ H j) :
    Rounded G g r t S M := by
  choose U sub cnt gain using fun i => (full i).1
  refine ⟨onSet Sᶜ U, fun j => D g r j S, fun _ => sub _,fun j => (cnt j).le,?_,?_⟩
  · intro j V hv lt
    exact (h j).2 V hv (lt.trans_le (Nat.ceil_le.mpr (test j (mem_compl.mp j.property))))
  intro i
  have total : (∑ k ∈ (univ : Finset ↥(Sᶜ)).erase i, -(∑ j ∈ U k, g i j)) ≤
      ∑ k ∈ Sᶜ, debit g i k := by
    rw [sum_set Sᶜ (debit g i)]
    refine le_trans (b := ∑ k ∈ (univ : Finset ↥(Sᶜ)).erase i, debit g i k) ?_ ?_
    · apply sum_le_sum
      intro k hk
      exact debit_trim leg (Subtype.coe_injective.ne (mem_erase.mp hk).1.symm) (sub k)
    exact sum_le_sum_of_subset_of_nonneg (f:=fun k : ↥(Sᶜ) => debit g i k)
      (erase_subset _ _) fun _ _ _ => debit_nonneg leg _ _
  have big := gain i
  rw [D,←sum_add_sum_compl S] at big
  unfold onSet D
  linarith

#print axioms rounded_test
#print axioms successful_cut_rounded

end Graviterra.Delay.Prefix

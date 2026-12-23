module
public import TetraStereo.Joined
import Mathlib.Tactic.Linarith

/-!
# Graviterra · From legal positions to mean budgets for each block
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]


omit [Fintype I] in
theorem restrict {G : Graph I} {g : I → J → ℝ} (leg : Legal G g) (B : Finset I) :
    Legal (induced G B) (onSet B g) :=
  ⟨fun _ => leg.cap _,fun _ _ j a b => Subtype.ext (leg.single _ _ j a b),
    fun _ _ ne => leg.block _ _ (Subtype.coe_injective.ne ne)⟩

theorem clipped [DecidableEq I] {G : Graph I} {g : I → J → ℝ} (leg : Legal G g)
    (hyp : Assertion.{u,v} G) (h : I → ℕ) (U : I → Finset J) (a : I → ℝ)
    (pos : ∀ i, 0 < h i) (hits : ∀ i, U i ⊆ P g i)
    (small : ∀ i, ∀ V ⊆ P g i, V.card < h i → ∑ j ∈ V, g i j ≤ a i)
    (large : ∀ i, a i + (∑ k ∈ univ.erase i, -(∑ j ∈ U k, g i j)) < ∑ j ∈ U i, g i j) :
    Law G (fun i => h i - 1) (fun i => (U i).card) := by
  have sm (i) (V : Finset J) (lt : V.card < h i) : ∑ j ∈ V, g i j ≤ a i := by
    let R := V.filter fun w => 0 < g i w
    have b : R ⊆ P g i := fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
    refine le_trans ?_ (small i R b ((card_filter_le _ _).trans_lt lt))
    unfold R
    rw [sum_filter]
    apply sum_le_sum
    intro w _
    split
    · exact le_rfl
    · exact le_of_not_gt (by assumption)
  obtain ⟨c,_,cap,one,block,kept,win⟩ := cut_clip G.q g a h leg.single leg.block pos sm U
    (fun i j hj => (mem_filter.mp (hits i hj)).2) large
  let z i j := min 1 (g i j / c i)
  have l := (assertion_iff G).mp hyp J z (fun i => h i - 1)
    ⟨cap,one,block⟩ (univ.biUnion U) (fun i => by
      rw [Nat.cast_sub (pos i),Nat.cast_one]
      exact win i)
  simpa only [z,kept] using l

omit [Fintype I] in
theorem blockLaw {G : Graph I} {g : I → J → ℝ} (leg : Legal G g)
    (B S : Finset I) (dj : Disjoint S B) (hyp : Assertion.{u,v} (induced G B))
    (r h T : I → ℕ) (budget : Budget g r (S ∪ B) T) (pos : ∀ i ∈ B, 0 < h i)
    (small : ∀ i ∈ B, ∀ V ⊆ P g i, V.card < h i → ∑ j ∈ V, g i j ≤ D g r i S) :
    Law (induced G B) (onSet B (fun i => h i - 1)) (onSet B (fun i => (T i:ℝ))) := by
  choose U sub cnt gain using fun i => (budget i).1
  have bound (i : B) :
      D g r i S + (∑ k ∈ (univ : Finset B).erase i, -(∑ j ∈ U k, g i j)) < ∑ j ∈ U i, g i j := by
    have total : (∑ k ∈ (univ : Finset B).erase i, -(∑ j ∈ U k, g i j)) ≤
        ∑ k ∈ B, debit g i k := by
      rw [sum_set B (debit g i)]
      refine le_trans (b := ∑ k ∈ (univ : Finset B).erase i, debit g i k) ?_ ?_
      · apply sum_le_sum
        intro k hk
        exact debit_trim leg (Subtype.coe_injective.ne (mem_erase.mp hk).1.symm) (sub k)
      exact sum_le_sum_of_subset_of_nonneg (f:=fun k : B => debit g i k) (erase_subset _ _) fun _ _ _ => debit_nonneg leg _ _
    have big := gain i
    rw [D,sum_union dj] at big
    unfold D
    linarith
  have l := clipped (restrict leg B) hyp (onSet B h) (onSet B U) (fun i => D g r i S)
    (fun i => pos _ i.property) (fun i => sub _) (fun i => small i i.property) bound
  simp only [onSet,cnt] at l
  exact l

omit [Fintype I] in
theorem Budget.base {G : Graph I} {g : I → J → ℝ} {r H : I → ℕ} {S : Finset I}
    (h : Budget g r S H) (leg : Legal G g) (i : I) : 1 + r i ≤ H i := by
  obtain ⟨U,_,cnt,big⟩ := (h i).1
  have cap : (∑ j ∈ U, g i j) ≤ (U.card : ℝ) := by
    simpa using (sum_le_sum (s := U) (fun j _ => leg.cap i j))
  have lt : (r i:ℝ) < (U.card:ℝ) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg fun _ _ => debit_nonneg leg i _))
      (big.trans_le cap)
  have : r i < U.card := by exact_mod_cast lt
  omega

omit [Fintype I] in
theorem Budget.mono {G : Graph I} {g : I → J → ℝ} {r H t : I → ℕ} {S B : Finset I}
    (h : Budget g r S H) (h' : Budget g r B t) (leg : Legal G g) (sb : S ⊆ B) : H ≤ t := by
  intro i
  obtain ⟨U,sub,cnt,big⟩ := (h' i).1
  have le : D g r i S ≤ D g r i B := add_le_add le_rfl <|
    sum_le_sum_of_subset_of_nonneg sb fun _ _ _ => debit_nonneg leg _ _
  exact le_of_not_gt fun l => (le.trans_lt big).not_ge ((h i).2 U sub (cnt.trans_lt l))

omit [Fintype I] in
theorem first {G : Graph I} {g : I → J → ℝ} {r H : I → ℕ} {S : Finset I}
    (leg : Legal G g) (h : Budget g r S H) (hyp : Assertion.{u,v} (induced G S)) :
    Law (induced G S) (onSet S r) (onSet S (fun i => (H i:ℝ))) := by
  have l := blockLaw leg S ∅ (by simp) hyp r (fun i => 1 + r i) H
    (by simpa using h) (fun _ _ => by omega) (fun i _ V _ lt => by
      have up : (∑ j ∈ V, g i j) ≤ (V.card:ℝ) := by
        simpa using (sum_le_sum (s := V) (fun j _ => leg.cap i j))
      simp only [D,sum_empty,add_zero]
      exact up.trans (Nat.cast_le.mpr (show V.card ≤ r i by omega)))
  simpa only [Nat.add_sub_cancel_left] using l

theorem cut_law {G : Graph I} {g : I → J → ℝ} {r H t : I → ℕ} {S : Finset I}
    (leg : Legal G g) (h : Budget g r S H) (full : Budget g r univ t)
    (left : Assertion.{u,v} (induced G S)) (right : Assertion.{u,v} (induced G Sᶜ))
    (l : ℝ) (nl : 0 ≤ l)
    (test : ∀ j ∉ S, costs G r S (fun i => H i) j ≤ l * H j) :
    Law G r (capAt S (fun i => H i) (fun i => t i) l) := by
  have pos (j) : 0 < H j := by have := h.base leg j; omega
  have R := blockLaw leg Sᶜ S disjoint_compl_right right r H t
    (by simpa using full) (fun i _ => pos i) (fun i _ => (h i).2)
  refine assembled G r S (fun i => H i) (fun i => t i) (fun j => H j - 1) l nl
    (first leg h left) R ?_
  intro j hj
  rw [Nat.cast_sub (pos j),Nat.cast_one,add_sub_cancel]
  exact test j hj

#print axioms cut_law

end Graviterra.Delay.Prefix

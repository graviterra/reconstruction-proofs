module
public import TetraStereo.TopChain
import Mathlib.Tactic.Linarith

/-!
# Graviterra · From prefix search to an actual order law
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]


theorem prefix_search {G : Graph I} {g : I → J → ℝ} {r t : I → ℕ}
    {S : Finset I} {M : I → ℝ}
    (leg : Legal G g) (left : Law (induced G S) (onSet S r) (onSet S M))
    (fit : ∀ i ∈ S, M i ≤ t i) (right : Assertion.{u,v} (induced G Sᶜ))
    (F : ↥(Sᶜ) → ℕ → Finset J) (top : Tops (onSet Sᶜ g) F) :
    let h (j : ↥(Sᶜ)) := ⌈costs G r S M j⌉₊
    let T := onSet Sᶜ t
    let gain (j : ↥(Sᶜ)) n := ∑ w ∈ F j n, g j w
    let loss (j : ↥(Sᶜ)) (u : ↥(Sᶜ) → ℕ) := ∑ k ∈ univ.erase j, -(∑ w ∈ F k (u k), g j w)
    let bad (u : ↥(Sᶜ) → ℕ) (j : ↥(Sᶜ)) := gain j (u j) - gain j (h j - 1) ≤ loss j u
    let ok (u : ↥(Sᶜ) → ℕ) := h ≤ u ∧ u ≤ T ∧ ∀ j, ¬ bad u j
    let step (u v : ↥(Sᶜ) → ℕ) :=
      ∃ j, bad u j ∧ u j < T j ∧ v = Function.update u j (u j + 1)
    let seen := Relation.ReflTransGen step h
    let done (u : ↥(Sᶜ) → ℕ) := ∀ v, ¬ step u v
    (∀ u, ok u → Law G r (fun i => t i)) ∧
      ((¬ h ≤ T ∧ ¬∃ v, ok v) ∨
       ((∀ u v, step u v → (∑ j, (T j - v j)) < ∑ j, (T j - u j)) ∧
        (∃ u, seen u ∧ done u) ∧
        (∀ u, seen u → done u → (ok u ∧ ∀ v, ok v → u ≤ v) ∨ ¬∃ v, ok v))) := by
  intro h T gain loss bad ok step seen done
  constructor
  · intro u hu
    apply rounded_test leg left fit right
    refine ⟨fun j => F j (u j),fun j => gain j (h j - 1),
      fun j => ((top j).2 _).1,?_,?_,?_⟩
    · intro j
      rw [((top j).2 _).2.1]
      exact (min_le_left _ _).trans (hu.2.1 j)
    · intro j V sub lt
      exact ((top j).2 (h j - 1)).2.2 V sub
        (Nat.le_sub_one_of_lt lt)
    intro j
    have more := lt_of_not_ge (hu.2.2 j)
    change gain j (h j - 1) + loss j u < gain j (u j)
    rw [add_comm]
    exact lt_sub_iff_add_lt.mp more
  by_cases start : h ≤ T
  · right
    refine least_prefix h T gain loss ?_ start
    intro j u v le
    apply sum_le_sum
    intro k hk
    apply neg_le_neg
    apply sum_le_sum_of_subset_of_nonpos ((top k).1 (le k))
    intro a ha _
    have pos : 0 < g k a := (mem_filter.mp (((top k).2 (v k)).1 ha)).2
    exact le_of_not_gt fun p => (mem_erase.mp hk).1 (Subtype.ext (leg.single _ _ a pos p))
  left
  exact ⟨start,fun ⟨_,hv⟩ => start (hv.1.trans hv.2.1)⟩

#print axioms prefix_search

theorem full_prefix_passes {G : Graph I} {g : I → J → ℝ} {r H t : I → ℕ}
    {S : Finset I} {M : I → ℝ} (leg : Legal G g) (h : Budget g r S H)
    (full : Budget g r univ t) (test : ∀ j ∉ S, costs G r S M j ≤ H j)
    (F : ↥(Sᶜ) → ℕ → Finset J) (top : Tops (onSet Sᶜ g) F) :
    ∀ j : ↥(Sᶜ), let b := ⌈costs G r S M j⌉₊
      b ≤ t j ∧
      (∑ w ∈ F j (t j), g j w) - (∑ w ∈ F j (b - 1), g j w) >
        ∑ k ∈ univ.erase j, -(∑ w ∈ F k (t k), g j w) := by
  intro i b
  have le : b ≤ H i := Nat.ceil_le.mpr (test i (mem_compl.mp i.property))
  refine ⟨le.trans (h.mono full leg (subset_univ S) i),?_⟩
  have small : (∑ w ∈ F i (b - 1), g i w) ≤ D g r i S := by
    apply (h i).2 _ (((top i).2 _).1)
    rw [((top i).2 _).2.1]
    have := h.base leg i
    exact (min_le_left _ _).trans_lt (by omega)
  have total : (∑ k ∈ (univ : Finset ↥(Sᶜ)).erase i, -(∑ j ∈ F k (t k), g i j)) ≤
      ∑ k ∈ Sᶜ, debit g i k := by
    rw [sum_set Sᶜ (debit g i)]
    refine le_trans (b := ∑ k ∈ (univ : Finset ↥(Sᶜ)).erase i, debit g i k) ?_ ?_
    · apply sum_le_sum
      intro k hk
      exact debit_trim leg (Subtype.coe_injective.ne (mem_erase.mp hk).1.symm) (((top k).2 _).1)
    exact sum_le_sum_of_subset_of_nonneg (f:=fun k : ↥(Sᶜ) => debit g i k)
      (erase_subset _ _) fun _ _ _ => debit_nonneg leg _ _
  obtain ⟨V,sub,cnt,big⟩ := (full i).1
  have gain : D g r i univ < ∑ j ∈ F i (t i), g i j :=
    big.trans_le (((top i).2 _).2.2 V sub cnt.le)
  rw [D,←sum_add_sum_compl S] at gain
  unfold D at small
  linarith

#print axioms full_prefix_passes

end Graviterra.Delay.Prefix

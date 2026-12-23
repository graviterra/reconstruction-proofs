module
public import TetraStereo.Rounded
import Mathlib.Tactic.Linarith

/-!
# Graviterra · Pruning losses at nonneighbors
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
theorem prune {G : Graph I} {g : I → J → ℝ} (leg : Legal G g) :
    ∃ z : I → J → ℝ, Legal G z ∧ (∀ i j, g i j ≤ z i j) ∧
      (∀ i j, 0 < z i j ↔ 0 < g i j) ∧
      (∀ i j, 0 < g i j → z i j = g i j) ∧
      (∀ i k j, i ≠ k → 0 < g k j → G.q i k = 0 → z i j = 0) ∧
      (∀ i j, (∀ k, g k j ≤ 0) → z i j = 0) ∧
      ∀ i k j, 0 < g k j → 0 < G.q i k → z i j = g i j := by
  let z i j := if 0 < g i j ∨ ∃ k, 0 < g k j ∧ 0 < G.q i k then g i j else 0
  have keep (i j) (h : 0 < g i j) : z i j = g i j := ite_eq_left (Or.inl h)
  have pos (i j) : 0 < z i j ↔ 0 < g i j := by
    unfold z
    split
    · rfl
    rename_i h
    simp [not_or.mp h |>.1]
  have edge (i k j) (hk : 0 < g k j) (e : 0 < G.q i k) : z i j = g i j :=
    ite_eq_left (Or.inr ⟨k,hk,e⟩)
  refine ⟨z,⟨?_,?_,?_⟩,?_,pos,keep,?_,?_,edge⟩
  · intro i j
    unfold z
    split
    · exact leg.cap _ _
    exact zero_le_one
  · intro i k j hi hk
    exact leg.single _ _ _ ((pos _ _).mp hi) ((pos _ _).mp hk)
  · intro i k ne w len
    by_cases e : 0 < G.q i k
    · let v j := if 0 < g i j ∨ 0 < g k j then w j else 0
      have lv : (∑ j, v j) ≤ G.q i k + 1 := (sum_le_sum
        (s:=univ) (f:=v) (g:=w) (fun j _ => by unfold v; split <;> omega)).trans len
      have improved (a) (eq : a = i ∨ a = k) :
          (∑ j, z a j * (w j : ℝ)) ≤ ∑ j, g a j * (v j : ℝ) := by
        apply sum_le_sum
        intro j _
        unfold v
        split
        · rename_i h
          have same : z a j = g a j := by
            rcases eq with rfl|rfl <;> rcases h with x|x
            · exact keep _ _ x
            · exact edge _ _ _ x e
            · exact edge _ _ _ x (by rw [G.symm]; exact e)
            · exact keep _ _ x
          rw [same]
        rename_i h
        rw [Nat.cast_zero,mul_zero]
        apply mul_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
        apply le_of_not_gt
        rw [pos]
        rcases eq with rfl|rfl
        · exact (not_or.mp h).1
        exact (not_or.mp h).2
      exact (leg.block i k ne v lv).imp ((improved i (.inl rfl)).trans)
        ((improved k (.inr rfl)).trans)
    have hit (a) (h : 0 < ∑ j, z a j * (w j : ℝ)) : ∃ j, 0 < g a j ∧ 0 < w j := by
      by_contra! nh
      apply h.not_ge
      apply sum_nonpos
      intro j _
      by_cases hp : 0 < g a j
      · simp [Nat.eq_zero_of_le_zero (nh j hp)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ((pos _ _).not.mpr hp)) (Nat.cast_nonneg _)
    by_contra! bad
    obtain ⟨a,ha,pa⟩ := hit i bad.1
    obtain ⟨b,hb,pb⟩ := hit k bad.2
    have ab : a ≠ b := by
      rintro rfl
      exact ne (leg.single i k a ha hb)
    have le := sum_le_sum_of_subset_of_nonneg (f:=w)
      (subset_univ ({a,b} : Finset J)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ab] at le
    omega
  · intro i j
    unfold z
    split
    · exact le_rfl
    rename_i h
    exact le_of_not_gt (not_or.mp h).1
  · intro i k j ne hk zero
    apply ite_eq_right
    rintro (hi|⟨a,ha,e⟩)
    · exact ne (leg.single i k j hi hk)
    rw [leg.single a k j ha hk,zero] at e
    exact lt_irrefl _ e
  · intro i j h
    apply ite_eq_right
    rintro (hi|⟨a,ha,_⟩)
    · exact (h _).not_gt hi
    exact (h _).not_gt ha

#print axioms prune

end Graviterra.Delay.Prefix

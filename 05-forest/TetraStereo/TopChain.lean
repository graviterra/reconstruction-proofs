module
public import TetraStereo.RandomOrders
import Mathlib.Tactic.Linarith

/-!
# Graviterra · Sorted hit prefixes and the stronger search
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]


/-- Exact top n positive positions, with the tie choice fixed by nesting. -/
def Tops (g : I → J → ℝ) (F : I → ℕ → Finset J) : Prop :=
  ∀ i, Monotone (F i) ∧ ∀ n, F i n ⊆ P g i ∧ (F i n).card = min n (P g i).card ∧
    ∀ V ⊆ P g i, V.card ≤ n → ∑ j ∈ V, g i j ≤ ∑ j ∈ F i n, g i j

omit [Fintype J] in
private theorem top_chain (x : J → ℝ) (A : Finset J) (pos : ∀ j ∈ A, 0 < x j) :
    ∃ F : ℕ → Finset J, Monotone F ∧
      ∀ n, F n ⊆ A ∧ (F n).card = min n A.card ∧
        ∀ V ⊆ A, V.card ≤ n → ∑ j ∈ V, x j ≤ ∑ j ∈ F n, x j := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    rcases A.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => ∅,monotone_const,fun n => by simp⟩
    obtain ⟨a,ha,best⟩ := exists_max_image A x ne
    obtain ⟨F,m,ok⟩ := ih (A.erase a) (erase_ssubset ha)
      (fun j hj => pos j (mem_erase.mp hj).2)
    let T : ℕ → Finset J := fun n => Nat.casesOn n ∅ fun k => insert a (F k)
    have absent (n) : a ∉ F n := fun h => notMem_erase _ _ ((ok n).1 h)
    refine ⟨T,?_,?_⟩
    · intro i j h
      cases i
      · exact empty_subset _
      cases j
      · omega
      exact insert_subset_insert a (m (Nat.le_of_succ_le_succ h))
    intro n
    cases n with
    | zero => simp [T]
    | succ n =>
      change insert a (F n) ⊆ A ∧ (insert a (F n)).card = min (n+1) A.card ∧
        ∀ V ⊆ A, V.card ≤ n+1 → ∑ j ∈ V, x j ≤ ∑ j ∈ insert a (F n), x j
      refine ⟨insert_subset ha ((ok n).1.trans (erase_subset _ _)),?_,?_⟩
      · rw [card_insert_of_notMem (absent n),(ok n).2.1,card_erase_of_mem ha]
        have := card_pos.mpr ne
        omega
      intro V sub card
      rw [sum_insert (absent n)]
      rcases V.eq_empty_or_nonempty with rfl|vn
      · rw [sum_empty]
        exact add_nonneg (pos a ha).le (sum_nonneg fun j hj =>
          (pos j (mem_erase.mp ((ok n).1 hj)).2).le)
      have pick : ∃ b ∈ V, V.erase b ⊆ A.erase a := by
        by_cases h : a ∈ V
        · exact ⟨a,h,erase_subset_erase _ sub⟩
        obtain ⟨b,hb⟩ := vn
        exact ⟨b,hb,fun j hj => mem_erase.mpr ⟨fun e => h (e ▸ (mem_erase.mp hj).2),
          sub (mem_erase.mp hj).2⟩⟩
      obtain ⟨b,hb,rest⟩ := pick
      rw [←add_sum_erase V x hb]
      exact add_le_add (best b (sub hb)) ((ok n).2.2 _ rest
        (by rw [card_erase_of_mem hb]; omega))

omit [Fintype I] in
theorem tops_exist (g : I → J → ℝ) : ∃ F, Tops g F := by
  choose F mono ok using fun i => top_chain (g i) (P g i)
    (fun j hj => (mem_filter.mp hj).2)
  exact ⟨F,fun i => ⟨mono i,ok i⟩⟩

#print axioms tops_exist

end Graviterra.Delay.Prefix

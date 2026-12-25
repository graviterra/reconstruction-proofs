module
public import TetraStereo.Ranking
public import TetraStereo.Filtration
public import Mathlib.Data.Nat.Find

@[expose] public section
/-!
# Graviterra · A common coloring for all budgets

A tie is won first by a label outside the designated color, then by a
label with a shorter active lifetime. This uses the same probes at every
budget, even when the least forcing sets depend on the budget.
-/
noncomputable section
namespace Graviterra.Resolution
open Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration
open scoped Classical
variable {V D : Type} [Fintype V] [Fintype D] {T r n : ℕ} {s : V → D → ℕ}

omit [Fintype V] in
theorem monotone_scores (s : V → D → ℕ) (n : ℕ) {A B : Set V} (h : A ⊆ B) :
    closedBy s n A ⊆ closedBy s n B := by
  intro i hi x
  obtain ⟨j,hj,u⟩ := hi x
  exact ⟨j,h hj,u⟩

omit [Fintype V] in
theorem active_of_forced {A : Set V} {i : V} (ha : i ∉ A) (hi : i ∈ closedBy s n A) :
    Active (closedBy s n) i :=
  monotone_scores s n (show A ⊆ {x | x ≠ i} from fun _ hx e => ha (e ▸ hx)) hi

omit [Fintype V] in
theorem union_coloring (hr : 0 < r) (H : Resolves s T r) : Coloring (closedBy s) T r := by
  obtain ⟨t,ht,h⟩ := H
  exact coloring_of_union hr (fun k => closedBy (t k)) h
    (fun k _ _ _ hmn _ A => decrease (t k) hmn A)
    (fun k _ _ hn => anti_of_refines (ht k) hn)

omit [Fintype V] in
private theorem necessary_pair {i j : V} (hi : Active (closedBy s n) i)
    (missing : i ∉ closedBy s n {x | x ≠ i ∧ x ≠ j}) :
    j ∉ closedBy s n {x | x ≠ i ∧ x ≠ j} := by
  intro hj
  apply missing
  intro x
  obtain ⟨k,hk,h⟩ := hi x
  by_cases e : k = j
  · subst k
    obtain ⟨a,ha,w⟩ := hj x
    exact ⟨a,ha,h.trans w⟩
  exact ⟨k,⟨hk,e⟩,h⟩

/-- Last budget where the label is hidden by all the other labels. -/
def lifetime (s : V → D → ℕ) (T : ℕ) (i : V) :=
  Nat.findGreatest (fun n => Active (closedBy s n) i) T

omit [Fintype V] in
theorem lifetime_iff (s : V → D → ℕ) (i : V) (hn : 1 ≤ n) (hT : n ≤ T) :
    Active (closedBy s n) i ↔ n ≤ lifetime s T i := by
  constructor
  · exact Nat.le_findGreatest (P := fun k => Active (closedBy s k) i) hT
  · intro h
    have hs : Active (closedBy s (lifetime s T i)) i :=
      (Nat.findGreatest_eq_iff.mp (show Nat.findGreatest
        (fun k => Active (closedBy s k) i) T = lifetime s T i from rfl)).2.1 (by omega)
    exact decrease s h _ hs

/-- Equality of the abstract coloring bound and the cost of strict *additive*
refinements, assuming that each active label has a least premise at each step. -/
theorem strict_iff_coloring (hr : 0 < r)
    (least : ∀ n, 1 ≤ n → n ≤ T → LeastPremises (closedBy s n)) :
    Resolves s T r ↔ Coloring (closedBy s) T r := by
  refine ⟨union_coloring hr,?_⟩
  rintro ⟨c,hc⟩
  let b (a : Fin r) (i : V) := if c i = a then T - lifetime s T i else T+1
  apply via_priorities c b
  intro n hn hT A i ha hi x
  have ai := active_of_forced ha hi
  obtain ⟨S,ho,hf,sub⟩ := least n hn hT i ai
  obtain ⟨j,hj,hs⟩ := hf x
  refine ⟨j,sub A ha hi hj,hs,?_⟩
  by_cases col : c j = c i
  · have ne : i ≠ j := fun e => ho (e.symm ▸ hj)
    have missing : i ∉ closedBy s n {k | k ≠ i ∧ k ≠ j} := by
      intro hm
      exact (sub {k | k ≠ i ∧ k ≠ j} (fun h => h.1 rfl) hm hj).2 rfl
    have off : ¬Active (closedBy s n) j :=
      fun aj => hc i j ⟨ne,n,hn,hT,ai,aj,missing,necessary_pair ai missing⟩ col.symm
    have u := (lifetime_iff s i hn hT).mp ai
    have v := mt (lifetime_iff s j hn hT).mpr off
    simp only [b,ite_eq_left col,ite_eq_left rfl]
    omega
  · simp only [b,ite_eq_right col,ite_eq_left rfl]
    omega

end Graviterra.Resolution
end


module
public import TetraStereo.AsymptoticLeading
public import TetraStereo.CostRealization

@[expose] public section
/-! Graviterra · The copoint optimization is exactly the robust integer budget. -/
noncomputable section
namespace Graviterra.Cost
open Finset Filter Topology Graviterra.Capped Graviterra.Capped.Peel Graviterra.Endpoint
open scoped Classical IntermediateField
variable {V : Type} [Fintype V] {C : Set V → Set V} {i : V} {A : Set V}
  {r c t : ℝ} {h : ℕ}


theorem possible_iff (cl : Closed C) (ht : 0 ≤ t) (i : V) (A : Set V) (k : ℕ) :
    possibleAt (plus A (C:=C) (i:=i)) (minus A) t k ↔ Budget C i A t k := by
  rw [budget_iff cl ht]
  simp only [possibleAt,Feasible,Absorption.Game.word,score_menu,Set.mem_univ,forall_const]

theorem positive_iff [Nonempty A] (cl : Closed C) (ht : 0 ≤ t) :
    Positive (plus A (C:=C) (i:=i)) (minus A) t ↔ ∃ k, Budget C i A t k := by
  rw [← integral_positive ht]
  exact exists_congr (fun k => possible_iff cl ht i A k)

theorem price_eq (cl : Closed C) (ht : 0 ≤ t) (k : ℕ)
    (hk : ∀ j, Budget C i A t j ↔ k ≤ j) :
    price (plus A (C:=C) (i:=i)) (minus A) t = k := by
  have e (j) : possibleAt (plus A (C:=C) (i:=i)) (minus A) t j ↔ k ≤ j :=
    (possible_iff cl ht i A j).trans (hk j)
  let S := {j | possibleAt (plus A (C:=C) (i:=i)) (minus A) t j}
  have h1 : k ∈ S := (e _).mpr le_rfl
  exact le_antisymm (Nat.sInf_le (s:=S) h1) ((e _).mp (Nat.sInf_mem (s:=S) ⟨k,h1⟩))

/-- Arbitrary finite capped closures, with an arbitrary rival set. The
threshold and leading coefficient are conclusions of the optimization. -/
theorem automatic (cl : Closed C) (hr : 0 < r)
    (cut : ∀ t : ℝ, 0 ≤ t → ((∃ k, Budget C i A t k) ↔ t < r)) :
    IsAlgebraic ℚ r ∧ ∃ (m : ℕ) (a : ℝ), 1 ≤ m ∧
      Leading (plus A (C:=C) (i:=i)) (minus A) r m a := by
  have bad (k) : ¬ Budget C i A r k :=
    fun e => lt_irrefl r ((cut r hr.le).mp ⟨k,e⟩)
  let _ : Nonempty A := has_rival bad
  let _ : Nonempty (Poles C i) := by
    obtain ⟨X,_⟩ := Capped.extend (C:=C) (i:=i) ⟨∅,cl.empty⟩ (by simp)
    exact ⟨X⟩
  have dis (e : Poles C i) : Disjoint (plus A e) (minus A e) := by
    apply Set.disjoint_left.mpr
    exact fun _ hp hn => hn (cl.ext _ (Set.mem_insert_of_mem _ hp))
  have eq (t) (ht : 0 ≤ t) :
      Positive (plus A (C:=C) (i:=i)) (minus A) t ↔ t < r :=
    (positive_iff cl ht).trans (cut t ht)
  obtain ⟨ha,m,a,_,hm,_,_,hl⟩ := finite_threshold hr dis
    (fun t ht => (eq t ht).mpr) (fun e => lt_irrefl r ((eq _ hr.le).mp e))
  exact ⟨ha,m,a,hm,hl⟩

end Graviterra.Cost

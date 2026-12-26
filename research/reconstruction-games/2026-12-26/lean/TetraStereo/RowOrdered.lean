module
public import TetraStereo.RowLayers
public import TetraStereo.ClosureMenu

@[expose] public section
/-! Graviterra · Both sharp ordered examples require only one extra target. -/
noncomputable section
namespace Graviterra.Capped.Row
open Peel Finset Filter Topology
open scoped Classical


variable {h k : ℕ}

theorem groups (hk : 0 < k) (b : Bool) (h : ℕ) :
    Run (P b) (N b) (rate k b) (Set.univ : Set (Label h k)) h := by
  have suffixes (n a : ℕ) (e : a+n=h) :
      Run (P b) (N b) (rate k b) (suffix h k a) n := by
    induction n generalizing a with
    | zero =>
      apply Run.stop
      rw [no_free hk]
      exact Set.eq_empty_iff_forall_notMem.mpr fun i hi => by
        change a ≤ i.1.val at hi
        omega
    | succ n ih =>
      let g : Fin h := ⟨a,by omega⟩
      apply Run.next
      · rw [no_free hk]
        exact ⟨(g,0),Nat.le_refl a⟩
      rw [no_free hk]
      change Run _ _ _ (suffix h k g.val \ charged _ _ _ (suffix h k g.val)) _
      rw [charged_group hk]
      have eq : suffix h k g.val \ {i : Label h k | i.1 = g} = suffix h k (a+1) := by
        ext i
        simp only [suffix,Set.mem_sdiff,Set.mem_ofPred_eq,Fin.ext_iff,g]
        omega
      rw [eq]
      exact ih _ (by omega)
  simpa [suffix] using suffixes h 0 (zero_add _)

theorem has_gain (hk : 0 < k) (b : Bool) (e : Label h k) : (P b e).Nonempty := by
  cases b
  · exact ⟨e,rfl,by simp [win]⟩
  have nt : Nontrivial (Fin (k+1)) := by
    rw [← Fintype.one_lt_card_iff_nontrivial,Fintype.card_fin];omega
  obtain ⟨a,ne⟩ := exists_ne e.2
  exact ⟨(e.1,a),rfl,by simpa [win] using ne⟩

theorem same (b : Bool) (e f : Label h k) (eq : e.1 = f.1)
    (d : Disjoint (P b e) (N b f)) : e = f := by
  by_contra ne
  have ne' : e.2 ≠ f.2 := fun e2 => ne (Prod.ext eq e2)
  cases b
  · exact Set.disjoint_left.mp d (show e ∈ P false e from ⟨rfl,by simp [win]⟩)
      (Or.inr ⟨eq,by simpa [win] using ne'⟩)
  · exact Set.disjoint_left.mp d (show f ∈ P true e from ⟨eq.symm,by simpa [win] using Ne.symm ne'⟩)
      (Or.inr ⟨rfl,by simp [win]⟩)

theorem unmarked [NeZero h] (hk : 0 < k) (b : Bool) :
    ∃ C, Implements C (none : Option (Label h k)) some (P b) (N b) := by
  refine no_markers _ _ (separate b) ?_ ?_
  · intro e f sub
    obtain ⟨i,hi⟩ := has_gain hk b e
    have eq := same b e f (hi.1.symm.trans (sub hi).1)
      (Disjoint.mono_left sub (separate b f))
    rw [eq]
  · intro e f d
    rcases lt_trichotomy e.1 f.1 with lt|eq|lt
    · obtain ⟨i,hi⟩ := has_gain hk b e
      exact False.elim (Set.disjoint_left.mp d hi (.inl (hi.1.trans_lt lt)))
    · rw [same b e f eq d]
    · rintro i (le|⟨eq,_⟩)
      · exact Or.inl (le.trans lt)
      · exact Or.inl (eq.trans_lt lt)

end Graviterra.Capped.Row

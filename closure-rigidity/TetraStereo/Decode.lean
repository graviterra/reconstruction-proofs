module
public import TetraStereo.Exact

@[expose] public section

/-!
# Graviterra · Reconstruction from omissions of pairs

One-probe hypotheses are needed only at cost one. The comparison of two
realizations allows different probe sets, with no correspondence between them.
-/
noncomputable section
namespace Graviterra.Resolution
open Graviterra.Scores Graviterra.Filtration
open Graviterra.Saturation (neighborhood K Proper cut)
open scoped Classical

variable {V : Type} {F : Set V → Set V}

/-- Every label is hidden by the others and has a least witness set. -/
def Principal (F : Set V → Set V) : Prop :=
  (∀ i, Active F i) ∧ LeastPremises F

theorem pair_graph (cl : Closed F) (pr : Principal F) :
    F = neighborhood (K F) ∧ (∀ ⦃i j⦄, K F i j → K F j i) ∧
    (∀ i, ¬ K F i i) ∧ ∀ i, ∃ j, K F i j := by
  have link (i : V) (S : Set V) (ho : i ∉ S) (hi : i ∈ F S)
      (least : ∀ A, i ∉ A → i ∈ F A → S ⊆ A) (j : V) : K F i j ↔ j ∈ S := by
    constructor
    · intro edge
      by_contra hj
      apply edge.2.2.2.1
      exact cl.2.2.1 S (cut i j) (fun _ hz =>
        ⟨fun e => ho (e ▸ hz),fun e => hj (e ▸ hz)⟩) hi
    · intro hj
      have ne : i ≠ j := fun e => ho (e.symm ▸ hj)
      have missing : i ∉ F (cut i j) := fun h =>
        (least (cut i j) (fun v => v.1 rfl) h hj).2 rfl
      refine ⟨ne,pr.1 i,pr.1 j,missing,?_⟩
      intro forced
      have sub : {x | x ≠ i} ⊆ F (cut i j) := by
        intro k hk
        by_cases e : k = j
        · exact e.symm ▸ forced
        exact cl.2.1 _ ⟨hk,e⟩
      apply missing
      rw [← cl.2.2.2 (cut i j)]
      exact cl.2.2.1 _ _ sub (pr.1 i)
  have eq : F = neighborhood (K F) := by
    funext A
    ext i
    obtain ⟨S,ho,hi,least⟩ := pr.2 i (pr.1 i)
    constructor
    · intro h
      by_cases ha : i ∈ A
      · exact Or.inl ha
      exact Or.inr (fun j e => least A ha h ((link i S ho hi least j).mp e))
    · rintro (ha|h)
      · exact cl.2.1 _ ha
      exact cl.2.2.1 S A (fun j hj => h j ((link i S ho hi least j).mpr hj)) hi
  refine ⟨eq,?_,fun _ h => h.1 rfl,?_⟩
  · intro i j h
    have swap : cut j i = cut i j := by ext; exact and_comm
    exact ⟨h.1.symm,pr.1 j,pr.1 i,swap.symm ▸ h.2.2.2.2,swap.symm ▸ h.2.2.2.1⟩
  · intro i
    by_contra! no
    have h : i ∈ neighborhood (K F) ∅ := Or.inr (fun j hj => (no j hj).elim)
    rw [← eq,cl.1] at h
    exact h

variable {D E : Type} [Fintype D] [Fintype E] [Nonempty D] [Nonempty E]
  {s : V → D → ℕ} {t : V → E → ℕ} {T r : ℕ}

/-- The graph of pairs singled out by the experiment determines all budgets. -/
theorem pair_reconstruction (ps : Principal (closedBy s 1)) (pt : Principal (closedBy t 1)) :
    K (closedBy s 1) = K (closedBy t 1) ↔
      ∀ n, 1 ≤ n → closedBy s n = closedBy t n := by
  constructor
  · intro same n hn
    obtain ⟨es,ss,is',fs⟩ := pair_graph (prefix_closed s (n := 1) le_rfl) ps
    obtain ⟨et,st,it,ft⟩ := pair_graph (prefix_closed t (n := 1) le_rfl) pt
    funext A
    ext i
    rw [neighborhood_law es ss is' fs hn,neighborhood_law et st it ft hn,same]
  · intro h
    rw [h 1 le_rfl]

/-- In this class even the price of strict realization can be read off at cost one. -/
theorem price_from_pairs [Fintype V] (ps : Principal (closedBy s 1))
    (hT : 1 ≤ T) (hr : 0 < r) :
    Resolves s T r ↔ ∃ c : V → Fin r, Proper (K (closedBy s 1)) c := by
  obtain ⟨eq,sym,irr,full⟩ := pair_graph (prefix_closed s (n := 1) le_rfl) ps
  exact neighborhood_exact eq sym irr full hT hr

#print axioms pair_reconstruction
#print axioms price_from_pairs
end Graviterra.Resolution
end


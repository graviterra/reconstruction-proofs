module
public import TetraStereo.Network

@[expose] public section
/-!
# Graviterra · Same minimum for abstract geometries and numerical refinements

All labels, all subsets and all positive budgets through T are covered together.
The graph G below is specified by the observed closure at cost one.
-/
noncomputable section
namespace Graviterra.Resolution
open Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration
open Graviterra.Saturation (neighborhood Proper)
open scoped Classical
variable {V D : Type} [Fintype V] [Fintype D] {T r n : ℕ} {s : V → D → ℕ}
variable {G : V → V → Prop}

omit [Fintype V] in
theorem prefix_closed [Nonempty D] (s : V → D → ℕ) (hn : 1 ≤ n) :
    Closed (closedBy s n) := by
  have ext (A : Set V) : A ⊆ closedBy s n A := fun i hi _ => ⟨i,hi,le_rfl⟩
  refine ⟨?_,ext,fun _ _ h => monotone_scores s n h,?_⟩
  · apply Set.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨d⟩ := ‹Nonempty D›
    obtain ⟨_,hj,_⟩ := coordinate_of_forced (decrease s hn ∅ hi) d
    exact hj
  · intro A
    apply Set.Subset.antisymm _ (ext _)
    intro i hi x
    obtain ⟨j,hj,h⟩ := hi x
    obtain ⟨k,hk,u⟩ := hj x
    exact ⟨k,hk,h.trans u⟩

theorem additive_iff_abstract [Nonempty D] (hr : 0 < r)
    (least : ∀ n, 1 ≤ n → n ≤ T → LeastPremises (closedBy s n)) :
    Resolves s T r ↔ Representable (closedBy s) T r := by
  rw [strict_iff_coloring hr least,representable_iff_coloring hr
    (fun _ hn _ => prefix_closed s hn) (fun _ _ _ h _ => decrease s h) least]

omit [Fintype V] in
theorem neighborhood_least (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (full : ∀ i, ∃ j, G i j) (hn : 1 ≤ n) :
    LeastPremises (closedBy s n) := by
  intro i hi
  have eq := neighborhood_law base sym irr full hn
  have h := ((eq {x | x ≠ i} i).mp hi).resolve_left (fun u => u rfl)
  refine ⟨{x | G i x},irr i,(eq _ i).mpr (Or.inr ⟨fun _ hx => hx,h.2⟩),?_⟩
  exact fun A ha hc j hj => (((eq A i).mp hc).resolve_left ha).1 j hj

omit [Fintype V] in
theorem neighborhood_edges (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (full : ∀ i, ∃ j, G i j) (hT : 1 ≤ T) :
    Adj (closedBy s) T = G := by
  funext i j
  apply propext
  constructor
  · rintro ⟨_,n,hn,_,hi,_,missing,_⟩
    by_contra bad
    have law := neighborhood_law base sym irr full hn
    have alive := ((law {x | x ≠ i} i).mp hi).resolve_left (fun h => h rfl)
    apply missing
    apply (law _ i).mpr
    refine Or.inr ⟨?_,alive.2⟩
    intro k e
    exact ⟨alive.1 k e,fun eq => bad (eq ▸ e)⟩
  · intro e
    have k : Graviterra.Saturation.K (closedBy s 1) i j := by
      rw [base,Graviterra.Saturation.neighborhood_K sym irr]
      exact e
    exact ⟨k.1,1,le_rfl,hT,k.2⟩

/-- Any realization of a neighborhood closure, on any finite probes. -/
theorem neighborhood_exact (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (full : ∀ i, ∃ j, G i j) (hT : 1 ≤ T) (hr : 0 < r) :
    Resolves s T r ↔ ∃ c : V → Fin r, Proper G c := by
  rw [strict_iff_coloring hr (fun _ hn _ => neighborhood_least base sym irr full hn)]
  unfold Coloring
  rw [neighborhood_edges base sym irr full hT]
  exact ⟨fun ⟨c,h⟩ => ⟨c,fun {_ _} e => h _ _ e⟩,fun ⟨c,h⟩ => ⟨c,fun _ _ e => h e⟩⟩

#print axioms additive_iff_abstract
#print axioms neighborhood_exact
#print axioms neighborhood_law

end Graviterra.Resolution
end


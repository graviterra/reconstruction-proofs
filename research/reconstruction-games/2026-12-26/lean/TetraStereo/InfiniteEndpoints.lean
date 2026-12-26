module
public import TetraStereo.InfiniteCheap
public import TetraStereo.InfinitePeriod
/-! # Graviterra · Exact upper and lower release budgets for every prescribed profile

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace Cheap

theorem exists_tower (h : PositiveList p) :
    ∃ (I : Type) (_ : Fintype I) (G : Option I → Set I),
      (∀ j, Disjoint (G j) (harm j)) ∧ Profile G harm univ p ∧ sharp G p := by
  induction p with
  | nil =>
    refine ⟨Empty,inferInstance,fun _ => ∅,fun _ => Set.empty_disjoint _,?_,?_⟩
    · rw [show (univ : Finset Empty) = ∅ by simp];exact .end'
    · intro l T Y he
      rw [Allowed] at he
      exact ⟨fun _ => T,by simp [he],by simp [he],fun i => i.elim⟩
  | cons m p ih =>
    obtain ⟨I,f,G,hd,hg,hs⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hm := h m (List.mem_cons_self ..)
    exact ⟨Fin m ⊕ I,inferInstance,above m G,disjoint hd,layers hg hm,prepend hs hm⟩

theorem lower_sharp (h : PositiveList p) :
    ∃ (I : Type) (_ : Fintype I) (G : Option I → Set I)
      (C : Set (Option (I ⊕ Option I)) → Set (Option (I ⊕ Option I))),
      Profile G harm univ p ∧ Implements C none (some ∘ Sum.inl) G harm ∧
      ∀ l T, Guaranteed C none (Set.range (some ∘ Sum.inl)) l T ↔
        ∃ T' ≤ T, ∃ Y, Allowed l p T' Y := by
  obtain ⟨I,f,G,hd,hg,hs⟩ := exists_tower h
  obtain ⟨C,hc⟩ := markers G harm hd
  refine ⟨I,f,G,C,hg,hc,fun l T => ?_⟩
  have eq : Budget G harm l T ↔ Guaranteed C none (Set.range (some ∘ Sum.inl)) l T :=
    hc.2 _ (Nat.cast_nonneg l) (fun _ => 1) T
  rw [←eq]
  refine ⟨(bounds hg hd l).2 T,?_⟩
  rintro ⟨T',ht,Y,h⟩
  obtain ⟨x,hx,hx',hw⟩ := hs l T' Y h
  exact ⟨x,by rw [Fintype.sum_option,hx',hx];exact ht,fun a _ => hw a⟩

end Cheap

theorem Deck.nonempty {D : Deck} (h : D.layers p) (he : p ≠ []) : Nonempty D.cols := by
  unfold Deck.layers at h
  generalize (univ : Finset D.rows) = S at h
  cases h with
  | end' => contradiction
  | step h _ =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨j,_⟩ := witness ha
    exact ⟨j⟩

theorem upper_sharp (h : PositiveList p) (he : p ≠ []) :
    ∃ (D : Deck) (C : Set (Option D.rows) → Set (Option D.rows)),
      D.layers p ∧ Closed C ∧
      ∀ l T, Guaranteed C none (Set.range some) l T ↔ cap l p ≤ T := by
  obtain ⟨D,hp,hs⟩ := Tile.upper_sharp h
  have := Deck.nonempty hp he
  obtain ⟨C,hc,h'⟩ := D.closure
  exact ⟨D,C,hp,hc,fun l T => (h' l T).trans (hs l T)⟩

theorem all_coefficients {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (d : ℕ) (hd : d = 0 → q ≤ r) :
    ∃ (D : Deck) (p : List ℕ) (C : Set (Option D.rows) → Set (Option D.rows)),
      p.length = d+2 ∧ D.layers p ∧ Closed C ∧
      ∀ l, q ≤ l+1 → ∀ T, Guaranteed C none (Set.range some) l T ↔ formula r q (l+1) d ≤ T := by
  obtain ⟨D,p,hp,h,h'⟩ := spectrum hr hq d hd
  have := Deck.nonempty h (by rintro rfl;simp at hp)
  obtain ⟨C,hc,he⟩ := D.closure
  exact ⟨D,p,C,hp,h,hc,fun l hl T => (he l T).trans (h' l hl T)⟩

theorem balance_move {u v : ℕ} (h : v+2 ≤ u) (hl : 0 < l) :
    (1+l*u)*(1+l*v) < (1+l*(u-1))*(1+l*(v+1)) := by
  have e : u = u-1+1 := by omega
  have hf : v < u-1 := by omega
  conv_lhs => rw [e]
  nlinarith [Nat.mul_lt_mul_of_pos_left hf (show 0 < l*l by positivity)]

end Graviterra.Capped.Depth

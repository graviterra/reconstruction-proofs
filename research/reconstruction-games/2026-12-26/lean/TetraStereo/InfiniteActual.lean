module
public import TetraStereo.InfinitePoles
/-! # Graviterra · Simultaneous sharpness and copoint layer profiles

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace PolesLift

theorem upper_sharp (h : PositiveList p) (he : p ≠ []) :
    ∃ (D : Deck) (C : Set (Option D.rows) → Set (Option D.rows)),
      D.layers p ∧ Implements C none some D.P D.N ∧
      Profile (wins C none (Set.range some)) (losses C none (Set.range some)) univ p ∧
      ∀ l T, Guaranteed C none (Set.range some) l T ↔ cap l p ≤ T := by
  obtain ⟨D,hp,hs⟩ := Tile.upper_sharp h
  have := Deck.nonempty hp he
  obtain ⟨C,hc,hc'⟩ := native hp D.dis D.anti D.bridge
  refine ⟨D,C,hp,hc,hc',fun l T => ?_⟩
  have eq : Budget D.P D.N l T ↔ Guaranteed C none (Set.range some) l T :=
    hc.2 _ (Nat.cast_nonneg l) (fun _ => 1) T
  exact eq.symm.trans (hs l T)

theorem lower_sharp (h : PositiveList p) :
    ∃ (I : Type) (_ : Fintype I) (G : Option I → Set I)
      (C : Set (Option (I ⊕ Option I)) → Set (Option (I ⊕ Option I))),
      Profile G Cheap.harm univ p ∧ Implements C none (some ∘ Sum.inl) G Cheap.harm ∧
      Profile (wins C none (Set.range (some ∘ Sum.inl)))
        (losses C none (Set.range (some ∘ Sum.inl))) univ p ∧
      ∀ l T, Guaranteed C none (Set.range (some ∘ Sum.inl)) l T ↔
        ∃ T' ≤ T, ∃ Y, Allowed l p T' Y := by
  obtain ⟨I,f,G,hd,hg,hs⟩ := Cheap.exists_tower h
  obtain ⟨C,hc,hc'⟩ := auxiliary hg hd
  refine ⟨I,f,G,C,hg,hc,?_,fun l T => ?_⟩
  · convert hc' using 1
    ext; simp
  have eq : Budget G Cheap.harm l T ↔ Guaranteed C none (Set.range (some ∘ Sum.inl)) l T :=
    hc.2 _ (Nat.cast_nonneg l) (fun _ => 1) T
  rw [←eq]
  refine ⟨(bounds hg hd l).2 T,?_⟩
  rintro ⟨T',ht,Y,h⟩
  obtain ⟨x,hx,hx',hw⟩ := hs l T' Y h
  exact ⟨x,by rw [Fintype.sum_option,hx',hx];exact ht,fun a _ => hw a⟩

theorem explicit {d r q : ℕ} (hr : 0 < r) (hq : 0 < q) (hd : d = 0 → q ≤ r) :
    ∃ (D : Deck) (p : List ℕ) (C : Set (Option D.rows) → Set (Option D.rows)) (W : ℝ → ℕ),
      D.layers p ∧ p.length = d+2 ∧ Implements C none some D.P D.N ∧
      Profile (wins C none (Set.range some)) (losses C none (Set.range some)) univ p ∧
      Digits.RealPrice D.P D.N W ∧ Tendsto (fun t => (W t:ℝ)/t^(d+1)) atTop (𝓝 (r/q:ℝ)) ∧
      (∀ l : ℕ, q ≤ l+1 → W l = formula r q (l+1) d) ∧
      (Nat.Coprime q r → let f := fun M : ℕ => W ((M-1:ℕ):ℝ); Period.has f q ∧ ∀ t, Period.has f t → q ∣ t) := by
  obtain ⟨D,p,_,W,H,hp,_,rest⟩ := Mixed.explicit hr hq hd
  have := Deck.nonempty H (by rintro rfl;simp at hp)
  obtain ⟨C,hc,hc'⟩ := native H D.dis D.anti D.bridge
  exact ⟨D,p,C,W,H,hp,hc,hc',rest⟩

theorem classification {d : ℕ} {c : ℝ} (hd : 0 < d) :
    (∃ (D : Deck) (p : List ℕ) (C : Set (Option D.rows) → Set (Option D.rows)) (W : ℝ → ℕ),
      D.layers p ∧ p.length = d ∧ Implements C none some D.P D.N ∧
      Profile (wins C none (Set.range some)) (losses C none (Set.range some)) univ p ∧
      Digits.RealPrice D.P D.N W ∧ Tendsto (fun t => (W t:ℝ)/t^(d-1)) atTop (𝓝 c)) ↔
    ∃ r q : ℕ, 0 < r ∧ 0 < q ∧ (d = 1 → q = 1) ∧ (d = 2 → q ≤ r) ∧ c = (r:ℝ)/q := by
  rw [← Mixed.classification hd]
  constructor
  · rintro ⟨D,p,C,W,H,hp,hc,_,rest⟩
    exact ⟨D,p,C,W,H,hp,hc,rest⟩
  rintro ⟨D,p,_,W,H,hp,_,rest⟩
  have := Deck.nonempty H (by rintro rfl;simp at hp;omega)
  obtain ⟨C,hc,hc'⟩ := native H D.dis D.anti D.bridge
  exact ⟨D,p,C,W,H,hp,hc,hc',rest⟩

end PolesLift
end Graviterra.Capped.Depth


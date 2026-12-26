module
public import TetraStereo.DepthClosure
/-! # Graviterra · Transporting the deletion profile across a layer extension

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

theorem relay {S : Finset I} (h : Profile P N S p) (e : I ↪ A) (r : J → B)
    (hp : ∀ i j, e i ∈ Q (r j) ↔ i ∈ P j) (hn : ∀ i j, e i ∈ L (r j) ↔ i ∈ N j)
    (hr : ∀ j i, e i ∈ Q j → ∃ t, i ∈ P t ∧ ∀ b, e b ∈ L j ↔ b ∈ N t) :
    Profile Q L (S.map e) p := by
  induction h with
  | end' => rw [map_empty];exact .end'
  | @step S p ne _ ih =>
    have E : remain Q L (S.map e) = (remain P N S).map e := by
      ext a
      constructor
      · intro ha
        obtain ⟨ha,h⟩ := mem_filter.mp ha
        obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
        refine mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,fun j hj => ?_⟩,rfl⟩
        obtain ⟨b,hb,hm⟩ := h (r j) ((hp i j).mpr hj)
        obtain ⟨t,ht,rfl⟩ := mem_map.mp hb
        exact ⟨t,ht,(hn t j).mp hm⟩
      · intro ha
        obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
        obtain ⟨hi,h⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨mem_map.mpr ⟨i,hi,rfl⟩,fun j hj => ?_⟩
        obtain ⟨t,ht,ht'⟩ := hr j i hj
        obtain ⟨b,hb,hm⟩ := h t ht
        exact ⟨e b,mem_map.mpr ⟨b,hb,rfl⟩,(ht' b).mpr hm⟩
    have F : front Q L (S.map e) = (front P N S).map e := by
      rw [front,E,front,map_sdiff]
    rw [←card_map (f:=e) (s:=front P N S),←F]
    exact .step (by rw [F];exact ne.map) (by rw [E];exact ih)

structure Deck where
  rows : Type
  cols : Type
  [fr : Fintype rows]
  [fc : Fintype cols]
  P : cols → Set rows
  N : cols → Set rows
  dis : ∀ j, Disjoint (P j) (N j)
  gain : ∀ j, (P j).Nonempty
  anti : ∀ i j, P i ⊆ P j → P j ⊆ P i
  bridge : ∀ i j, Disjoint (P i) (N j) → N j ⊆ N i

attribute [instance] Deck.fr Deck.fc

namespace Deck
variable (D : Deck)

def layers (p : List ℕ) := Profile D.P D.N univ p
def price (l H : ℕ) := ∀ T, Budget D.P D.N l T ↔ H ≤ T

theorem closure [Nonempty D.cols] :
    ∃ C, Closed C ∧ ∀ l T, Guaranteed C (none : Option D.rows) (Set.range some) l T ↔
      Budget D.P D.N l T := by
  obtain ⟨C,hc⟩ := no_markers D.P D.N D.dis D.anti D.bridge
  exact ⟨C,hc.1,fun l T => (hc.2 _ (Nat.cast_nonneg l) (fun _ => 1) T).symm⟩

def empty : Deck where
  rows := Empty
  cols := Empty
  P := fun _ => ∅
  N := fun _ => ∅
  dis := fun j => j.elim
  gain := fun j => j.elim
  anti := fun j => j.elim
  bridge := fun j => j.elim

theorem empty_layers : empty.layers [] := by
  change Profile empty.P empty.N (univ : Finset Empty) []
  rw [show (univ : Finset Empty) = ∅ by simp]
  exact .end'

theorem empty_price (l) : empty.price l 0 := by
  intro T
  exact ⟨fun _ => Nat.zero_le _,fun _ => ⟨fun _ => 0, by simp,fun a => Empty.elim a⟩⟩

end Deck
end Graviterra.Capped.Depth

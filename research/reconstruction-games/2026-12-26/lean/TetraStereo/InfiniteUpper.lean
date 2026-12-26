module
public import TetraStereo.InfiniteJoin
/-! # Graviterra · The product upper endpoint is attained at each prescribed profile

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace Tile
variable (U : Tile) (D : Deck)

theorem split (l T : ℕ) : Budget (U.join D).P (U.join D).N l T ↔
    ∃ (x : U.cols → ℕ) (y : D.cols → ℕ), (∑ i, x i) + (∑ j, y j) ≤ T ∧
      (∀ a, 1 + l * (∑ j, y j) ≤ ∑ i, if a ∈ U.P i then x i else 0) ∧
      ∀ a, 1 ≤ ∑ j, (y j:ℝ) * rowGap D.P D.N l a j := by
  let val := fun (z : U.cols ⊕ D.cols → ℕ) (a : U.rows ⊕ D.rows) =>
    ∑ i, (z i:ℝ)*rowGap (U.join D).P (U.join D).N l a i
  have e₁ (z : U.cols ⊕ D.cols → ℕ) (a : U.rows) :
      1 ≤ val z (Sum.inl a) ↔
        1 + l * (∑ j, z (.inr j)) ≤ ∑ i, if a ∈ U.P i then z (.inl i) else 0 := by
    unfold val
    rw [Fintype.sum_sum_type]
    have e : (∑ i, (z (.inl i):ℝ)*rowGap (U.join D).P (U.join D).N l (.inl a) (.inl i)) =
        ((∑ i, if a ∈ U.P i then z (.inl i) else 0 : ℕ):ℝ) := by
      rw [Nat.cast_sum]
      apply sum_congr rfl;intro i _
      by_cases h : a ∈ U.P i <;> simp [rowGap,h]
    rw [e]
    simp [rowGap,←sum_mul,←Nat.cast_sum]
    norm_cast
    rw [Nat.mul_comm _ l]
  have e₂ (z : U.cols ⊕ D.cols → ℕ) (a : D.rows) :
      val z (Sum.inr a) = ∑ j, (z (.inr j):ℝ)*rowGap D.P D.N l a j := by
    unfold val
    rw [Fintype.sum_sum_type]
    simp [rowGap]
  constructor
  · rintro ⟨z,hz,h⟩
    rw [Fintype.sum_sum_type] at hz
    exact ⟨_,_,hz,fun a => (e₁ z a).mp (h _ (Set.mem_univ _)),fun a =>
      (h (Sum.inr a) (Set.mem_univ _)).trans_eq (e₂ z a)⟩
  · rintro ⟨x,y,hx,h₁,h₂⟩
    let z := Sum.elim x y
    refine ⟨z, (Fintype.sum_sum_type z).le.trans hx,?_⟩
    rintro (a|a) _
    · exact (e₁ z a).mpr (h₁ a)
    · exact (h₂ a).trans_eq (e₂ z a).symm

theorem cost (hD : D.price l Y) (hU : U.need (1+l*Y) n) : (U.join D).price l (Y+n) := by
  intro T
  rw [split]
  constructor
  · rintro ⟨x,y,c,h,h'⟩
    have e := (hD _).mp ⟨y,le_rfl,fun a _ => h' a⟩
    have e' := (hU _).mp ⟨x,le_rfl,fun a =>
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left l e) 1) (h a)⟩
    omega
  · intro e
    obtain ⟨x,hx,h⟩ := (hU n).mpr le_rfl
    obtain ⟨y,hy,h'⟩ := (hD Y).mpr le_rfl
    exact ⟨x,y,by omega,fun a =>
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left l hy) 1) (h a),fun a => h' a (Set.mem_univ _)⟩

abbrev single (m : ℕ) (h : 0 < m) : Tile where
  rows := Fin m
  cols := Fin m
  nr := ⟨⟨0,h⟩⟩
  P := fun j => {j}
  hits := fun i => ⟨i,rfl⟩
  gain := fun j => ⟨j,rfl⟩
  anti := by simp

theorem single_cost (h : 0 < m) (n) : (single m h).need n (m*n) := by
  intro T
  simp only [single,Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,hx,h'⟩
    simp at h'
    simpa using le_trans (sum_le_sum (s:=univ) (fun i _ => h' i)) hx
  · intro e
    exact ⟨fun _ => n,by simpa using e,by simp⟩

theorem upper_sharp (h : PositiveList p) : ∃ D : Deck, D.layers p ∧ ∀ l, D.price l (cap l p) := by
  induction p with
  | nil => exact ⟨Deck.empty,Deck.empty_layers,Deck.empty_price⟩
  | cons m p ih =>
    obtain ⟨D,hD,h'⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hm := h m (List.mem_cons_self ..)
    refine ⟨(single m hm).join D,?_,fun l => cost _ _ (h' l) (single_cost hm _)⟩
    simpa only [Fintype.card_fin] using profile (single m hm) D hD

end Tile
end Graviterra.Capped.Depth

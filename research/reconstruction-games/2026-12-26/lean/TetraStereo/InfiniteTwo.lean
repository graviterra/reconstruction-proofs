module
public import TetraStereo.InfiniteSlots
/-! # Graviterra · Every depth-two coefficient via balanced multiple covers

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace Tile
variable {r q : ℕ}

abbrev packs (r q : ℕ) := {s : Finset (Fin r) // s.card = q}

theorem extend (h : q ≤ r) {s : Finset (Fin r)} (hs : s.card ≤ q) :
    ∃ j : packs r q, s ⊆ j.1 := by
  obtain ⟨j,hj,_,he⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simpa using h)
  exact ⟨⟨j,he⟩,hj⟩

abbrev all_sets (hq : 0 < q) (h : q ≤ r) : Tile where
  rows := Fin r
  cols := packs r q
  nr := ⟨⟨0,hq.trans_le h⟩⟩
  P := fun j => ↑j.1
  hits := by
    intro a
    obtain ⟨j,hj⟩ := extend h (s:={a}) (by rw [card_singleton];exact hq)
    exact ⟨j,hj (mem_singleton_self _)⟩
  gain := fun j => Finset.coe_nonempty.mpr (card_pos.mp (j.2.symm ▸ hq))
  anti := fun i j h => (eq_of_subset_of_card_le h (by rw [i.2,j.2])) ▸ Set.Subset.rfl

theorem multi (hq : 0 < q) (h : q ≤ r) (hm : 0 < m) :
    (all_sets hq h).need m (r*m ⌈/⌉ q) := by
  intro T
  rw [ceilDiv_le_iff_le_mul hq]
  constructor
  · rintro ⟨x,hx,hs⟩
    have hh := sum_le_sum (s:=univ) fun i _ => hs i
    have eq (j : packs r q) : (∑ i, @ite ℕ (i ∈ (all_sets hq h).P j) (Classical.propDecidable _) (x j) 0) = q*x j := by
      exact Eq.trans (sum_congr rfl (g:=fun i => if i ∈ j.1 then x j else 0) fun i _ =>
        by by_cases hi : i ∈ j.1 <;> simp [hi]) (by simp [j.2])
    rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
    simp only [Fintype.card_fin] at hh
    apply le_trans _ (Nat.mul_le_mul_left q hx)
    rw [mul_sum]
    exact hh.trans_eq (sum_congr rfl fun j _ => eq j)
  · intro he
    have ht : m ≤ T := Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right m h).trans he) hq
    obtain ⟨z,hz,hs,hi⟩ := slots (hm.trans_le ht) (show r*m ≤ T*q by rwa [Nat.mul_comm T])
    let S := fun a => univ.filter fun i => z a i = 1
    have hS (a) : (S a).card ≤ q := by
      calc
        _ = ∑ i, if z a i = 1 then 1 else 0 := by simp [S]
        _ ≤ ∑ i, z a i := sum_le_sum fun i _ => by split <;> omega
        _ ≤ _ := hs a
    choose j hj using fun a => extend h (hS a)
    let x := fun s : packs r q => ∑ a, if j a = s then 1 else 0
    refine ⟨x,by unfold x;rw [sum_comm];simp,fun i => ?_⟩
    have eq (s : packs r q) :
        (@ite ℕ (i ∈ (all_sets hq h).P s) (Classical.propDecidable _) (x s) 0) =
        ∑ a, if j a = s then (if i ∈ (all_sets hq h).P (j a) then 1 else 0) else 0 := by
      unfold x
      rw [←sum_filter,←sum_filter]
      by_cases h' : i ∈ (all_sets hq h).P s
      · rw [ite_eq_left h']
        exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2,ite_eq_left h']
      · rw [ite_eq_right h']
        exact (sum_eq_zero fun a ha => by rw [(mem_filter.mp ha).2,ite_eq_right h']).symm
    apply le_trans _ (sum_congr (s₁:=univ) rfl (fun s _ => (eq s).symm)).le
    rw [sum_comm,←hz i]
    apply sum_le_sum
    intro a _
    simp only [sum_ite_eq,mem_univ,ite_true]
    by_cases e : z a i = 1
    · have h' : i ∈ (all_sets hq h).P (j a) := hj a (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [e,ite_eq_left h']
    · have := hi ht a i
      omega

abbrev one := (single 1 zero_lt_one).join Deck.empty

theorem one_layers : one.layers [1] := by
  simpa using profile (single 1 zero_lt_one) _ Deck.empty_layers

theorem one_price (l) : one.price l 1 := by
  simpa using cost (single 1 zero_lt_one) _ (Deck.empty_price l) (single_cost zero_lt_one _)

theorem two (hq : 0 < q) (h : q ≤ r) : ∃ D : Deck, D.layers [r,1] ∧
    ∀ l, D.price l (1 + (r*(l+1) ⌈/⌉ q)) := by
  refine ⟨(all_sets hq h).join one,?_,fun l => ?_⟩
  · simpa using profile (all_sets hq h) _ one_layers
  · exact cost _ _ (one_price l) (by simpa [Nat.add_comm] using multi hq h (Nat.succ_pos l))

end Tile
end Graviterra.Capped.Depth

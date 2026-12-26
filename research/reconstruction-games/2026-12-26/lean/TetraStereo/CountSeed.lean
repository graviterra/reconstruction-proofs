module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Graviterra · A deterministic separation lemma for cyclic words

Michael J Reale, Ph.D. and ChatGPT Astra (AI).

All words share the interval [0,k) of wins and the losses at the positive
multiples of k, clipped to p−1. The difference set already accounts for
all nonzero shifts. Label-dependent positions strictly between k and 2k
then separate different words at zero shift.
-/
noncomputable section
open Finset

namespace Graviterra.Absorption
namespace Seeds

variable {p k : ℕ} [NeZero p]

def win (p k : ℕ) : Finset (ZMod p) :=
  (range k).image fun u : ℕ => (u : ZMod p)

def lose (p k : ℕ) : Finset (ZMod p) :=
  (range (p / k + 1)).image fun u => ((min (k * u + k) (p - 1) : ℕ) : ZMod p)

def tag (p k i : ℕ) : ZMod p := ((k + 1 + i : ℕ) : ZMod p)

omit [NeZero p] in
theorem win_card : (win p k).card ≤ k := card_image_le.trans (card_range _).le

omit [NeZero p] in
theorem lose_card : (lose p k).card ≤ p / k + 1 := card_image_le.trans (card_range _).le

omit [NeZero p] in
theorem win_val (hp : 2*k < p) {x : ZMod p} (hx : x ∈ win p k) : x.val < k := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have hu' := mem_range.mp hu
  rwa [ZMod.val_natCast_of_lt (show u < p by omega)]

omit [NeZero p] in
theorem lose_val (hp : 2*k < p) {x : ZMod p} (hx : x ∈ lose p k) :
    x.val = k ∨ 2*k ≤ x.val := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  rw [ZMod.val_natCast_of_lt (show min (k*u+k) (p-1) < p by omega)]
  rcases u with _ | u
  · simp only [Nat.mul_zero,Nat.zero_add]; omega
  · rw [Nat.mul_succ]; omega

omit [NeZero p] in
theorem tag_val (hp : 2*k < p) {i : ℕ} (hi : i + 1 < k) :
    (tag p k i).val = k + 1 + i := by
  exact ZMod.val_natCast_of_lt (by omega)

theorem nonzero (hk : 0 < k) (s : ZMod p) (hs : s ≠ 0) :
    ∃ t, t ∈ win p k ∧ t+s ∈ lose p k := by
  have hs' : 0 < s.val := by
    by_contra! h
    apply hs
    rw [← ZMod.natCast_zmod_val s,Nat.eq_zero_of_le_zero h,Nat.cast_zero]
  have hsp := s.val_lt
  let u := (s.val - 1) / k
  have hu : u ≤ p / k := Nat.div_le_div_right (by omega)
  have hup : k*u ≤ s.val - 1 := Nat.mul_div_le _ _
  have hul : s.val - 1 < k*u + k := by
    have step := Nat.mod_add_div (s.val - 1) k
    have rem := Nat.mod_lt (s.val - 1) hk
    unfold u
    omega
  let v := min (k*u+k) (p-1)
  have hlow : s.val ≤ v := by unfold v; omega
  have hdist : v - s.val < k := by unfold v; omega
  refine ⟨((v-s.val : ℕ) : ZMod p),mem_image.mpr ⟨_,mem_range.mpr hdist,rfl⟩,?_⟩
  refine mem_image.mpr ⟨u,mem_range.mpr (by omega),?_⟩
  change (v : ZMod p) = _
  rw [Nat.cast_sub hlow,ZMod.natCast_zmod_val,sub_add_cancel]

omit [NeZero p] in
theorem extend {P N : Finset (ZMod p)} {w l : ℕ} (hp : 0 < p)
    (dis : Disjoint P N) (pw : P.card ≤ w) (nl : N.card ≤ l) (bound : w+l ≤ p) :
    ∃ P' N' : Finset (ZMod p), P ⊆ P' ∧ N ⊆ N' ∧
      P'.card = w ∧ N'.card = l ∧ Disjoint P' N' := by
  let : NeZero p := ⟨hp.ne'⟩
  have sn : P ⊆ Nᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp dis hx)
  have sz : w ≤ Nᶜ.card := by rw [card_compl,ZMod.card]; omega
  obtain ⟨A,ha,an,ea⟩ := exists_subsuperset_card_eq sn pw sz
  have sa : N ⊆ Aᶜ := fun _ hx => mem_compl.mpr fun h => mem_compl.mp (an h) hx
  have tz : l ≤ Aᶜ.card := by rw [card_compl,ZMod.card]; omega
  obtain ⟨B,hb,ba,eb⟩ := exists_subsuperset_card_eq sa nl tz
  exact ⟨A,B,ha,hb,ea,eb,disjoint_left.mpr fun _ h g => mem_compl.mp (ba g) h⟩

end Seeds
end Graviterra.Absorption

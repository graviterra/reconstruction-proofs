module
public import TetraStereo.CountSeed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section
/-! # Graviterra · Prescribed counts and every ordered cyclic separation at once

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
noncomputable section
open Finset
namespace Graviterra.Absorption

open Seeds

/-- Explicit sufficient bounds for all the ordered comparisons, even when
all words have independent unknown translations. No primality is needed. -/
theorem separated_words_of_size (I : Type) [Fintype I] {k p : ℕ} [NeZero p]
    (hc : Fintype.card I < k) (hp : 2*k < p) (W L : I → ℕ)
    (h : ∀ i, k+1 ≤ W i ∧ p/k+1+Fintype.card I ≤ L i ∧ W i + L i ≤ p) :
    ∃ P N : I → Finset (ZMod p),
      (∀ i, (P i).card = W i ∧ (N i).card = L i ∧ Disjoint (P i) (N i)) ∧
      ∀ i j (s : ZMod p), i ≠ j ∨ s ≠ 0 → ∃ t, t ∈ P i ∧ t+s ∈ N j := by
  classical
  let f := Fintype.equivFin I
  let r (i : I) := (f i).val
  have hr (i : I) : r i + 1 < k := lt_of_le_of_lt (f i).isLt hc
  let a (i : I) := insert (tag p k (r i)) (win p k)
  let d (i : I) := lose p k ∪ ((univ.erase i).image fun j => tag p k (r j))
  have dis (i : I) : Disjoint (a i) (d i) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hy with h'|h'
    · have hd := lose_val hp h'
      rcases mem_insert.mp hx with h''|h''
      · rw [h'',tag_val hp (hr i)] at hd
        have := hr i
        omega
      · have := win_val hp h''
        omega
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h'
      rcases mem_insert.mp hx with hij|h''
      · have e := congrArg ZMod.val hij
        rw [tag_val hp (hr j),tag_val hp (hr i)] at e
        exact (mem_erase.mp hj).1 (f.injective <| Fin.ext <| show r j = r i by omega)
      · have := win_val hp h''
        rw [tag_val hp (hr j)] at this
        omega
  have pwd (i : I) : (a i).card ≤ W i :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right win_card 1).trans (h i).1)
  have nld (i : I) : (d i).card ≤ L i := by
    refine (card_union_le _ _).trans ((Nat.add_le_add lose_card ?_).trans (h i).2.1)
    exact card_image_le.trans (card_erase_le.trans card_univ.le)
  choose P N hpw hnl hw hl hd using fun i =>
    Seeds.extend (show 0 < p by omega) (dis i) (pwd i) (nld i) (h i).2.2
  refine ⟨P,N,fun i => ⟨hw i,hl i,hd i⟩,?_⟩
  intro i j s hne
  by_cases hs : s = 0
  · subst s
    have hij : i ≠ j := hne.resolve_right (not_not.mpr rfl)
    refine ⟨tag p k (r i),hpw i (mem_insert_self _ _),?_⟩
    rw [add_zero]
    exact hnl j (mem_union_right _ (mem_image.mpr ⟨i,mem_erase.mpr ⟨hij,mem_univ _⟩,rfl⟩))
  · obtain ⟨t,ht,ht'⟩ := Seeds.nonzero (show 0 < k by omega) s hs
    exact ⟨t,hpw i (mem_insert_of_mem ht),hnl j (mem_union_left _ ht')⟩

/-- The separation lemma of GAMES §2. A fixed positive lower density of
both signs suffices for every large enough cyclic order. -/
theorem separated_words (I : Type) [Fintype I] {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℕ, ∀ (p : ℕ) [NeZero p], B ≤ p → ∀ (W L : I → ℕ),
      (∀ i, γ*p ≤ W i ∧ γ*p ≤ L i ∧ W i + L i ≤ p) →
      ∃ P N : I → Finset (ZMod p),
        (∀ i, (P i).card = W i ∧ (N i).card = L i ∧ Disjoint (P i) (N i)) ∧
        ∀ i j (s : ZMod p), i ≠ j ∨ s ≠ 0 → ∃ t, t ∈ P i ∧ t+s ∈ N j := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/γ)
  let k := n + Fintype.card I + 1
  have hc : Fintype.card I < k := by unfold k; omega
  have hk : 2 ≤ γ * (k:ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hγ).mp hn).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold k;omega)) hγ.le)
  obtain ⟨b,hb⟩ := exists_nat_gt (2*((k:ℝ)+1)/γ)
  refine ⟨b+2*k+1,?_⟩
  intro p _ hbp W L h
  apply separated_words_of_size I hc (by omega)
  have hlarge : 2*((k:ℝ)+1) ≤ γ*p := by
    rw [mul_comm γ]
    exact ((div_lt_iff₀ hγ).mp hb).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hγ.le)
  have hdiv : (↑(p/k) : ℝ) * k ≤ p := by exact_mod_cast Nat.div_mul_le_self p k
  have hsmall : 2 * (↑(p/k) : ℝ) ≤ γ*p := by
    have h₁ := mul_le_mul_of_nonneg_right hk (show 0 ≤ (↑(p/k) : ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hdiv hγ.le
    linarith
  intro i
  obtain ⟨w,l,z⟩ := h i
  refine ⟨?_,?_,z⟩
  · have : (k:ℝ)+1 ≤ W i := by linarith
    exact_mod_cast this
  · have hi : (Fintype.card I : ℝ) ≤ k := by exact_mod_cast hc.le
    have : (↑(p/k) : ℝ)+1+Fintype.card I ≤ L i := by linarith
    exact_mod_cast this

end Graviterra.Absorption

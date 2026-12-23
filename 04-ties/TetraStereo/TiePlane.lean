module
public import TetraStereo.TieExtrema

/-!
# Graviterra · Exact determination in two dimensions
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A nonzero planar direction admits at most two indispensable winners.
Any profile saving a measurement needs two distinct tie incidences.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Capacity Module
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {A : I → D → ℝ} {H : (D → ℕ) → ℝ}

lemma two_winners (hd : Fintype.card D = 2) (ha : ∀ i, ∃ p, high A i p)
    (H : (D → ℕ) → ℝ) (w : D → ℕ) :
    (univ.filter fun i => w ≠ 0 ∧ eval (A i) w = H w).card ≤ 2 := by
  by_cases zero : w = 0
  · simp [zero]
  obtain ⟨a,na⟩ : ∃ a, 0 < w a := by
    by_contra! bad
    exact zero (funext fun a => Nat.eq_zero_of_le_zero (bad a))
  obtain ⟨b,ne,eq⟩ : ∃ b, a ≠ b ∧ (univ : Finset D) = {a,b} := by
    obtain ⟨x,y,h,e⟩ := card_eq_two.mp (card_univ.trans hd)
    have u : a ∈ ({x,y} : Finset D) := e ▸ mem_univ a
    rcases mem_insert.mp u with rfl|u
    · exact ⟨y,h,e⟩
    obtain rfl := mem_singleton.mp u
    exact ⟨x,h.symm,e.trans (by rw [pair_comm])⟩
  have read (x : D → ℝ) (p : D → ℕ) :
      eval x p = (p a:ℝ) * x a + p b * x b := by
    unfold eval
    rw [eq,sum_pair ne]
  choose q hq using ha
  let δ := fun i => (w a:ℝ) * q i b - w b * q i a
  let M := univ.filter fun i => w ≠ 0 ∧ eval (A i) w = H w
  have oriented (i j : M) (n : i ≠ j) :
      0 < δ i * (A i b - A j b) := by
    have e := (mem_filter.mp i.property).2.2.trans (mem_filter.mp j.property).2.2.symm
    have pos := mul_pos (show (0:ℝ) < w a by exact_mod_cast na)
      (sub_pos.mpr (hq i j (fun h => n (Subtype.ext h.symm))))
    rw [read,read] at pos e
    unfold δ
    linear_combination pos + (q i.val a : ℝ) * e
  let f : M → Bool := fun i => decide (0 < δ i)
  have inj : Function.Injective f := by
    intro i j h
    have e : 0 < δ i ↔ 0 < δ j := by
      exact Iff.trans (decide_eq_true_iff.symm) (Iff.trans (iff_of_eq (congrArg (· = true) h)) decide_eq_true_iff)
    by_contra n
    rcases mul_pos_iff.mp (oriented i j n) with a|a <;>
      rcases mul_pos_iff.mp (oriented j i (Ne.symm n)) with b|b
    · linarith only [a.2,b.2]
    · exact b.1.not_ge (e.mp a.1).le
    · exact a.1.not_ge (e.mpr b.1).le
    linarith only [a.2,b.2]
  simpa only [Fintype.card_coe,Fintype.card_bool] using Fintype.card_le_of_injective f inj

lemma plane_price (hd : Fintype.card D = 2) (ha : ∀ i, ∃ p, high A i p)
    (U : Finset (D → ℕ)) :
    Fintype.card I * Fintype.card D ≤ total A H U := by
  let S (i : I) := U.filter fun w => w ≠ 0 ∧ eval (A i) w = H w
  let c (i) := payment (Fintype.card D) (dim (active A H U i))
  have hits (i) : dim (active A H U i) ≤ (S i).card := by
    have s : hull (active A H U i) ≤ cols (S i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨w,h,rfl⟩
      by_cases z : w = 0
      · rw [z,show vector (0 : D → ℕ) = 0 by ext;simp [vector]]
        exact Submodule.zero_mem _
      exact Submodule.subset_span
        ⟨w,mem_filter.mpr ⟨h.1,z,h.2⟩,rfl⟩
    exact (Submodule.finrank_mono s).trans (dim_le _)
  have per (i) : 4 ≤ 2*c i + (S i).card := by
    have h := hits i
    unfold c payment
    rw [hd]
    split <;> omega
  have count : (∑ i, (S i).card) ≤ 2 * U.card := by
    unfold S
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ U, 2 := by
        apply sum_le_sum
        intro w _
        rw [← card_filter]
        exact two_winners hd ha H w
      _ = _ := by simp [mul_comm]
  have t := sum_le_sum (s := univ) (fun i _ => per i)
  simp only [sum_const,smul_eq_mul,card_univ,sum_add_distrib,← mul_sum] at t
  change Fintype.card I * Fintype.card D ≤ U.card + ∑ i, c i
  rw [hd]
  omega

theorem plane [Nontrivial D] (hd : Fintype.card D = 2) (law : ∀ p, same A H p)
    (ha : ∀ i, ∃ p, high A i p) :
    IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A H E ∧ E.card = n} (2*Fintype.card I) := by
  obtain ⟨m,a,b⟩ := (shared_counts law ha).1
  obtain ⟨U,_,e⟩ := b.1
  have low := (plane_price (H := H) hd ha U).trans_eq e
  obtain ⟨E,_,h,c⟩ := (maxima A H law ha).1
  have eq := le_antisymm ((a.2 ⟨E,h,rfl⟩).trans c) low
  rw [hd,mul_comm] at eq
  rw [← eq]
  exact cleanDet law a

#print axioms plane
end Graviterra.Ties
end

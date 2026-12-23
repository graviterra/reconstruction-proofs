module
public import TetraStereo.Slice

@[expose] public section
/-!
# Graviterra · Integral slopes separating the rays at infinity
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset Filter Module Graviterra.Capacity Graviterra.Facets
open scoped Classical
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D}
set_option maxHeartbeats 1400000


variable {T : Finset (Finset ℕ)}
lemma absentIndex {S : Finset ℕ} (sub : S ⊆ D) (size : S.card < D.card)
    (close : S.card + 1 = D.card) : ∃ i : ↥D, S = D.erase i.val := by
  obtain ⟨i,hD,hS⟩ := exists_of_ssubset (show S ⊂ D from ⟨sub,fun h => size.not_ge (card_le_card h)⟩)
  exact ⟨⟨i,hD⟩,eq_of_subset_of_card_le
    (fun t ht => mem_erase.mpr ⟨fun h => hS (show i ∈ S by rwa [← show t = i from h]),sub ht⟩)
    (by rw [card_erase_of_mem hD]; omega)⟩

lemma single_ray (diag : ∀ i : ↥D, b i i = 1)
    (off : ∀ i t : ↥D, i ≠ t → b i t = 0)
    (s : ↥D → ℝ) (hz : ∀ i ∈ D.erase j.val, valD b s i = 0)
    (i : ℕ) : valD b s i = (b i j : ℝ)*s j := by
  unfold valD
  apply sum_eq_single j
  · intro t _ h
    have e := hz t.val (mem_erase.mpr ⟨fun l => h (Subtype.ext l),t.property⟩)
    rw [at_diag diag off] at e
    simp [e]
  · simp

lemma ray_sign (sub : D ⊆ range n) (diag : ∀ i : ↥D, b i i = 1)
    (off : ∀ i t : ↥D, i ≠ t → b i t = 0)
    (good : validD b n (D.erase j.val)) (i : ℕ) (hi : i ∈ range n) (out : i ∉ D) :
    0 < b i j := by
  obtain ⟨s,hz,pos⟩ := good
  have hj : 0 < s j := by rw [← at_diag diag off j s]; exact pos _ (sub j.property) (by simp)
  have hp := pos i hi (fun h => out (mem_of_mem_erase h))
  rw [single_ray diag off s hz] at hp
  exact_mod_cast pos_of_mul_pos_left hp hj.le

theorem slopes (sub : D ⊆ range n)
    (diag : ∀ i : ↥D, b i i = 1) (off : ∀ i t : ↥D, i ≠ t → b i t = 0)
    (good : ∀ S ∈ T, validD b n S) (chosen : D.erase j.val ∈ T) :
    ∃ w : Rest j → ℕ,
      (∀ t : Rest j, w t = 0 ↔ D.erase t.val.val ∈ T) ∧
      (∀ i ∈ range n, ∀ t : Rest j, 0 ≤ b i t.val + (w t : ℤ)*b i j) ∧
      (∀ i ∈ range n, i ∉ D → ∀ t : Rest j, 0 < b i t.val + (w t : ℤ)*b i j) := by
  let w : Rest j → ℕ := fun t =>
    if D.erase t.val.val ∈ T then 0 else (range n).sup (fun i => (b i t.val).natAbs) + 1
  have big (i) (hi : i ∈ range n) (out : i ∉ D) (t : Rest j) :
      0 < b i t.val + (w t : ℤ)*b i j := by
    have hj := ray_sign sub diag off (good _ chosen) i hi out
    have h : (w t : ℤ) ≤ (w t : ℤ) * b i j := le_mul_of_one_le_right (by omega) (by omega)
    by_cases e : D.erase t.val.val ∈ T
    · have := ray_sign sub diag off (good _ e) i hi out
      omega
    have hle := le_sup (f := fun u => (b u t.val).natAbs) hi
    unfold w at *
    simp only [e,↓reduceIte] at *
    omega
  refine ⟨w,fun t => by simp [w],?_,big⟩
  intro i hi t
  by_cases e : i ∈ D
  · have pos (u : ↥D) : 0 ≤ b i u := by
      change 0 ≤ b (⟨i,e⟩ : ↥D).val u
      by_cases h : (⟨i,e⟩ : ↥D) = u
      · rw [h,diag];decide
      rw [off _ _ h]
    exact add_nonneg (pos _) (mul_nonneg (by omega) (pos _))
  exact (big i hi e t).le

end Graviterra.Sweep
end

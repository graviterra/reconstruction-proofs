module
public import TetraStereo.Slope

@[expose] public section
/-!
# Graviterra · Counting the surviving rays in the affine chart
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset Filter Module Graviterra.Capacity Graviterra.Facets
open scoped Classical
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D}
set_option maxHeartbeats 1400000


variable {T : Finset (Finset ℕ)} {w : Rest j → ℕ} {S : Finset ℕ} {s : ↥D → ℝ}

lemma ext_height (i : ℕ) (hj : 0 < b i j)
    (pos : ∀ t : Rest j, 0 < b i t.val + (w t : ℤ)*b i j)
    (nonneg : ∀ t, 0 ≤ s t) (zero : valD b s i = 0) (nz : s ≠ 0) :
    0 < elev j w s := by
  unfold valD at zero
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at zero
  have hj' : (0 : ℝ) < b i j := by exact_mod_cast hj
  have ne : ∃ t : Rest j, 0 < s t.val := by
    by_contra! bad
    have h (t : Rest j) : s t.val = 0 := le_antisymm (bad t) (nonneg _)
    simp only [h,mul_zero,sum_const_zero,add_zero,mul_eq_zero,hj'.ne',false_or] at zero
    apply nz
    ext t
    by_cases e : t = j
    · exact e.symm ▸ zero
    exact h ⟨t,e⟩
  have p : 0 < ∑ t : Rest j, ((b i t.val:ℝ) + w t * (b i j:ℝ)) * s t.val := by
    have l (t : Rest j) : (0:ℝ) < (b i t.val:ℝ) + w t * (b i j:ℝ) := by exact_mod_cast pos t
    obtain ⟨t,ht⟩ := ne
    exact sum_pos' (fun u _ => mul_nonneg (l _).le (nonneg _)) ⟨t,mem_univ _,mul_pos (l _) ht⟩
  simp only [add_mul,sum_add_distrib] at p
  apply pos_of_mul_pos_right _ hj'.le
  unfold elev
  simp only [mul_sub,mul_sum]
  simp_rw [show ∀ t : Rest j, (b i j:ℝ) * (w t * s t.val) =
      (w t:ℝ) * b i j * s t.val by intro t; ring]
  linarith

lemma height_iff (sub : D ⊆ range n) (card : D.card = d+1)
    (diag : ∀ i : ↥D, b i i = 1) (off : ∀ i t : ↥D, i ≠ t → b i t = 0)
    (good : ∀ U ∈ T, U ⊆ D ∧ validD b n U) (chosen : D.erase j.val ∈ T)
    (low : ∀ t : Rest j, w t = 0 ↔ D.erase t.val.val ∈ T)
    (high : ∀ i ∈ range n, i ∉ D → ∀ t : Rest j, 0 < b i t.val + (w t : ℤ)*b i j)
    (inc : S ⊆ range n) (size : S.card = d)
    (hz : ∀ i ∈ S, valD b s i = 0)
    (hp : ∀ i ∈ range n, i ∉ S → 0 < valD b s i) :
    0 < elev j w s ↔ S ∉ T := by
  have vanish (u : ↥D) (hu : u.val ∈ S) : s u = 0 :=
    (at_diag diag off u s).symm.trans (hz _ hu)
  have positive (u : ↥D) (hu : u.val ∉ S) : 0 < s u :=
    (hp _ (sub u.property) hu).trans_eq (at_diag diag off u s)
  by_cases inside : S ⊆ D
  · obtain ⟨u,rfl⟩ := absentIndex inside (by omega) (by omega)
    have pu := positive u (by simp)
    unfold elev
    by_cases e : u = j
    · subst u
      have h (t : Rest j) : s t.val = 0 := vanish t.val
        (mem_erase.mpr ⟨fun l => t.property (Subtype.ext l),t.val.property⟩)
      simp only [h,mul_zero,sum_const_zero,zero_sub]
      exact iff_of_false (by linarith) (fun h => h chosen)
    let t : Rest j := ⟨u,e⟩
    have z : s j = 0 := vanish j
      (mem_erase.mpr ⟨fun l => e (Subtype.ext l.symm),j.property⟩)
    rw [z,sub_zero,sum_eq_single t]
    · rw [mul_pos_iff_of_pos_right pu, Nat.cast_pos]
      rw [← show w t = 0 ↔ D.erase u.val ∈ T from low t]
      omega
    · intro v _ h
      have zv : s v.val = 0 := vanish _
        (mem_erase.mpr ⟨fun l => h (Subtype.ext (Subtype.ext l)),v.val.property⟩)
      simp [zv]
    · simp
  obtain ⟨i,hi,out⟩ := not_subset.mp inside
  have ne : s ≠ 0 := by
    intro eq
    have rev : D ⊆ S := by
      intro t ht
      by_contra h
      have p := positive ⟨t,ht⟩ h
      simp [eq] at p
    have := card_le_card rev
    omega
  have nn (u : ↥D) : 0 ≤ s u := by
    by_cases h : u.val ∈ S
    · exact (vanish _ h).ge
    exact (positive _ h).le
  exact iff_of_true (ext_height i (ray_sign sub diag off (good _ chosen).2 _ (inc hi) out)
    (high i (inc hi) out) nn (hz i hi) ne) (fun h => inside (good _ h).1)

end Graviterra.Sweep
end

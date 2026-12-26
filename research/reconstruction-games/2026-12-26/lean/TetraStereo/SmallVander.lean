module
public import TetraStereo.SmallTrace

@[expose] public section
/-! Graviterra · A lower bound for the Vandermonde via the Hermite trace matrix. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


theorem Grid.nonzeroC {A : Mat n ℚ} (h : Grid B k A) (ha : (ratC A).det ≠ 0) :
    1 ≤ B.w (k+1)*‖(ratC A).det‖ := by
  have key : (ratC A).det = (A.det:ℂ) := ((algebraMap ℚ ℂ).map_det A).symm
  have hz : A.det ≠ 0 := by intro e;apply ha;rw [key,e,Rat.cast_zero]
  rw [key,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,rat_det]
  exact h.nonzero hz

theorem Grid.trace_bound {A : Mat n ℚ} (h : Grid B k A) (t : ℕ) (ht : t ≤ 2*(n+1)) :
    |((trace (A^t):ℚ):ℝ)| ≤ B.w (k+2) := by
  have ht' := Track.aggregate (fun i => h.fit.powers le_rfl t ht i i) le_rfl
  rw [← map_pow] at ht'
  simpa [Matrix.trace,liftQ] using ht'.a

theorem Grid.trace_denom {d : ℕ} {A : Mat n ℚ} (hg : ∀ i j, Den d (A i j))
    (t : ℕ) (ht : t ≤ 2*(n+1)) :
    Den (d^(2*(n+1))) (trace (A^t)) :=
  Den.sum (fun i => (Den.powers hg t i i).lift (pow_dvd_pow d ht))

namespace Spectrum
variable {c : Vec n ℚ} {a : Vec n ℂ} (H : Spectrum B k c a)
include H

theorem vandermonde_lower : 1 ≤ B.w (k+3)*‖(vandermonde a).det‖ := by
  let D : Mat n ℚ := Matrix.of fun i j => trace (companion c ^ (i.val+j.val))
  have hg : Grid B (k+2) D := by
    obtain ⟨d,hp,hd,hq⟩ := H.grid.2
    exact ⟨fun i j => H.grid.trace_bound _ (by omega),d^(2*(n+1)),by positivity,
      (Grid.dpow B hd le_rfl).trans (B.mono (by omega)),
      fun i j => Grid.trace_denom hq _ (by omega)⟩
  have he : ratC D = (vandermonde a)ᵀ * vandermonde a := by
    ext i j
    change ((trace (companion c ^ (i.val+j.val)):ℚ):ℂ) = _
    rw [H.trace_power]
    simp only [Matrix.mul_apply,transpose_apply,vandermonde_apply,pow_add]
  have eq : (ratC D).det = (vandermonde a).det * (vandermonde a).det := by
    rw [he,det_mul,det_transpose]
  have hn := det_vandermonde_ne_zero_iff.mpr H.inj
  have hl := hg.nonzeroC (eq.symm ▸ mul_ne_zero hn hn)
  rw [eq,norm_mul] at hl
  by_cases hh : ‖(vandermonde a).det‖ ≤ 1
  · exact hl.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hh)
      (B.pos _).le)
  · exact one_le_mul_of_one_le_of_one_le (B.one _) (lt_of_not_ge hh).le

end Spectrum

end Graviterra.Absorption.Small

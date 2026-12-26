module
public import TetraStereo.SmallVander

@[expose] public section
/-! Graviterra · Lower bound for the centered trace. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


theorem Scale.mul {m k : ℕ} (S : Scale m) {x y : ℝ} (hx : x ≤ S.w k) (hy : y ≤ S.w k)
    (h : 0 ≤ y) : x*y ≤ S.w (k+1) :=
  (mul_le_mul hx hy h (S.pos _).le).trans ((sq _).symm.le.trans (S.power k (by omega)))

theorem Scale.add {m k : ℕ} (S : Scale m) {x y : ℝ} (hx : x ≤ S.w k) (hy : y ≤ S.w k) :
    x+y ≤ S.w (k+1) :=
  (add_le_add hx hy).trans ((two_mul _).symm.le.trans (S.twice _))

def centered (C : Mat n ℚ) : Mat n ℚ := trace C • (1 : Mat n ℚ) - ((n+1:ℕ):ℚ) • C

theorem Grid.centered {C : Mat n ℚ} (h : Grid B k C) :
    Grid B (k+2) (Small.centered C) := by
  obtain ⟨d,hp,hd,hq⟩ := h.2
  have ht : |((trace C:ℚ):ℝ)| ≤ B.w (k+1) := by
    simpa [Matrix.trace,liftQ] using (Track.aggregate (fun i => h.fit i i) le_rfl).a
  refine ⟨fun i j => ?_,d,hp,hd.trans (B.mono (by omega)), fun i j => ?_⟩
  · simp only [Small.centered,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast]
    apply le_trans (abs_sub _ _)
    apply B.add
    · rw [Matrix.one_apply]
      split
      · simpa using ht
      · simpa using (B.pos (k+1)).le
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (h.1 i j) (Nat.cast_nonneg _)).trans (B.summation _)
  · simp only [Small.centered,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    apply Den.sub
    · rw [Matrix.one_apply]
      split
      · rw [mul_one]
        exact Den.sum fun i => hq i i
      · rw [mul_zero];exact Den.zero _
    · have hn : Den 1 ((n+1:ℕ):ℚ) := ⟨n+1, by simp⟩
      simpa only [one_mul] using hn.mul (hq i j)

namespace Spectrum
variable {c : Vec n ℚ} {a : Vec n ℂ} (H : Spectrum B k c a)
include H

theorem centered_id : (ratC (centered (companion c))).det =
    ∏ j, (((trace (companion c):ℚ):ℂ) - ((n+1:ℕ):ℂ)*a j) := by
  let V := vandermonde a
  let q := trace (companion c)
  let C := companion c
  let D := diagonal (fun j => (q:ℂ)-((n+1:ℕ):ℂ)*a j)
  have ho : ratC (centered C) = (q:ℂ) • (1 : Mat n ℂ) - ((n+1:ℕ):ℂ) • ratC C := by
    ext i j
    simp [centered,ratC,q,C,Matrix.one_apply,apply_ite]
  have eq : V * ratC (centered C) = D * V := by
    rw [ho,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
      show V * ratC C = diagonal a * V from H.conjugates]
    ext i j
    simp [D,Matrix.diagonal_mul,sub_mul,mul_assoc]
  apply mul_left_cancel₀ (show V.det ≠ 0 from det_vandermonde_ne_zero_iff.mpr H.inj)
  rw [← det_mul,eq,det_mul,mul_comm,show D = _ from rfl,det_diagonal]

end Spectrum

end Graviterra.Absorption.Small

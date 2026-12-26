module
public import TetraStereo.SmallOffset

@[expose] public section
/-! Graviterra · Quantitative nonvanishing of the shifted trace. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


open Polynomial
theorem no_rat {p : ℚ[X]} (hp : p.Monic) (hi : Irreducible p)
    (hd : 2 ≤ p.natDegree) {z : ℂ} (hz : (overC p).eval z = 0) (q : ℚ) :
    z ≠ (q:ℂ) := by
  intro e
  rw [e,overC_aeval] at hz
  have he := minpoly.eq_of_irreducible_of_monic hi hz hp
  rw [show (q:ℂ) = algebraMap ℚ ℂ q by simp,minpoly.eq_X_sub_C] at he
  rw [he,natDegree_X_sub_C] at hd
  omega

namespace Spectrum
variable {c : Vec n ℚ} {a : Vec n ℂ} (H : Spectrum B k c a)
include H

theorem tau (hα : a 0 = (α:ℂ)) (hs : ∀ j, a j ≠ ((trace (companion c):ℚ):ℂ) / ((n+1:ℕ):ℂ)) :
    1 ≤ B.w (k+5)*|∑ i : Fin n, (a i.succ - (α:ℂ)).re| := by
  let q := trace (companion c)
  let z := fun j => (q:ℂ) - ((n+1:ℕ):ℂ)*a j
  have hh : ∀ j, z j ≠ 0 := by
    intro j e
    apply hs j
    rw [eq_div_iff (by positivity),mul_comm]
    exact (sub_eq_zero.mp e).symm
  have hn : (ratC (centered (companion c))).det ≠ 0 := by
    rw [H.centered_id]
    exact prod_ne_zero_iff.mpr (fun j _ => hh j)
  have h := H.grid.centered.nonzeroC hn
  rw [H.centered_id,Fin.prod_univ_succ,norm_mul,norm_prod] at h
  have trq : (q:ℂ) = (α:ℂ) + ∑ i : Fin n, a i.succ := by
    simpa [Fin.sum_univ_succ,hα,q] using H.trace_power 1
  have eu : |∑ i : Fin n, (a i.succ - (α:ℂ)).re| = ‖z 0‖ := by
    have e' := congrArg Complex.re trq
    simp at e'
    have p1 : z 0 = ((∑ i : Fin n, (a i.succ - (α:ℂ)).re : ℝ):ℂ) := by
      unfold z
      rw [hα]
      simp [sum_sub_distrib,←Complex.ofReal_ratCast]
      rw [e']
      push_cast
      ring
    rw [p1,Complex.norm_real,Real.norm_eq_abs]
  have hq : ‖(q:ℂ)‖ ≤ B.w (k+2) := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    simpa [q] using H.grid.trace_bound 1 (by omega)
  have hb (j) : ‖z j‖ ≤ B.w (k+3) := by
    apply le_trans (norm_sub_le _ _)
    apply B.add hq
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (H.bound j) (Nat.cast_nonneg _)).trans (B.summation _)
  have ht : ∏ i : Fin n, ‖z i.succ‖ ≤ B.w (k+4) := by
    apply le_trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hb i.succ))
    simpa using B.power (k := n) (k+3) (by omega)
  rw [eu]
  have hx := B.mul (B.mono (show k+3 ≤ k+4 by omega)) ht
    (prod_nonneg fun _ _ => norm_nonneg _)
  apply le_trans h
  exact (mul_left_comm _ _ _).le.trans (by
    rw [mul_comm (‖z 0‖)]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end Spectrum

end Graviterra.Absorption.Small

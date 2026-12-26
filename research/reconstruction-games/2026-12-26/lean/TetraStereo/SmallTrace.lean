module
public import TetraStereo.SmallQuant

@[expose] public section
/-! Graviterra · Complex roots and rational traces. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


abbrev ratC {m : ℕ} := (algebraMap ℚ ℂ).mapMatrix (m := Fin m)

structure Spectrum (B : Scale (n+1)) (k : ℕ) (c : Vec n ℚ) (a : Vec n ℂ) : Prop where
  grid : Grid B k (companion c)
  inj : Function.Injective a
  recur : ∀ j, a j ^ (n+1) = ∑ i, (c i : ℂ) * a j ^ i.val

namespace Spectrum
variable {c : Vec n ℚ} {a : Vec n ℂ} (H : Spectrum B k c a)
include H

theorem bound (j) : ‖a j‖ ≤ B.w (k+1) := by
  by_cases h : ‖a j‖ ≤ 1
  · exact h.trans (B.one _)
  have hh := lt_of_not_ge h
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans hh) n)
  calc
    _ = ‖a j ^ (n+1)‖ := by rw [norm_pow,pow_succ']
    _ ≤ ∑ i, ‖(c i:ℂ) * a j ^ i.val‖ := by rw [H.recur];exact norm_sum_le _ _
    _ ≤ ∑ _i : Fin (n+1), B.w k * ‖a j‖ ^ n := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_pow]
      have hc : ‖(c i:ℂ)‖ ≤ B.w k := by
        rw [← Complex.ofReal_ratCast, Complex.norm_real,Real.norm_eq_abs]
        simpa [companion] using H.grid.1 i (Fin.last n)
      exact mul_le_mul hc (pow_le_pow_right₀ hh.le (by omega)) (by positivity) (B.pos _).le
    _ ≤ _ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right (B.summation k)
        (pow_nonneg (norm_nonneg (a j)) n)

theorem conjugates : vandermonde a * ratC (companion c) = diagonal a * vandermonde a := by
  ext j i
  rw [Matrix.mul_apply,Matrix.diagonal_mul]
  refine Fin.lastCases ?_ (fun r => ?_) i
  · simp [ratC,vandermonde_apply,companion,mul_comm (a j ^ _),← pow_succ',H.recur]
  · simp [ratC,vandermonde_apply,companion_step,pow_succ']

theorem trace_power (l : ℕ) : ((trace ((companion c)^l):ℚ):ℂ) = ∑ j, a j ^ l := by
  let V := vandermonde a
  let D := diagonal a
  let C := ratC (companion c)
  have hv : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr H.inj)
  have eq : V*C^l=D^l*V := by
    induction l with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,pow_succ,←Matrix.mul_assoc,ih,Matrix.mul_assoc,
        show V*C=D*V from H.conjugates,Matrix.mul_assoc]
  calc
    _ = trace (C^l) := by
      unfold C
      rw [←map_pow]
      simp [ratC,Matrix.trace]
    _ = trace (V⁻¹*(V*C^l)) := by rw [nonsing_inv_mul_cancel_left _ _ hv]
    _ = trace (D^l) := by
      rw [eq,trace_mul_comm,mul_nonsing_inv_cancel_right _ _ hv]
    _ = _ := by simp [D,diagonal_pow]

end Spectrum

end Graviterra.Absorption.Small

module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Graviterra. A unit disk test for the extremal path polynomials

We use a real-part estimate on the closed disk and a direct separation
argument. This avoids any assumptions about winding numbers or root counts.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Polynomial

section Identities
variable {R : Type*} [CommRing R]

def geom (x : R) : ℕ → R
  | 0 => 0
  | n+1 => 1 + x * geom x n

def triangle (x : R) : ℕ → R
  | 0 => 0
  | n+1 => triangle x n + geom x (n+1)

theorem geom_mul (x : R) (m : ℕ) : (1-x) * geom x m = 1 - x^m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [geom, pow_succ]
    linear_combination x * ih

theorem triangle_mul (x : R) (m : ℕ) : (1-x) * triangle x m = m - x * geom x m := by
  induction m with
  | zero => simp [triangle, geom]
  | succ m ih =>
    rw [triangle, mul_add, ih, geom, Nat.cast_succ]
    ring

theorem path_identity (x : R) (m : ℕ) :
    (1-x)^2 * (1+x*triangle x m) = 1 + ((m:R)-2)*x - m*x^2 + x^(m+2) := by
  rw [pow_add]
  linear_combination x*(1-x) * triangle_mul x m - x^2 * geom_mul x m

theorem loop_identity (x : R) (m : ℕ) :
    (1-x) * ((1-x)*(1+x*triangle x m)+x) =
      1 + ((m:R)+1-2)*x - ((m:R)+1)*x^2 + x^(m+2) := by
  linear_combination path_identity x m

theorem loop_expand (x : R) (m : ℕ) :
    (1-x)*(1+x*triangle x m)+x = 1 + x * ((m:R) - x*geom x m) := by
  linear_combination x * triangle_mul x m
end Identities

theorem fejer (z : ℂ) (hz : ‖z‖ ≤ 1) (m : ℕ) :
    (m:ℝ) + Complex.normSq (geom z m) ≤ 2 * (triangle z m).re := by
  induction m with
  | zero => simp [geom, triangle]
  | succ m ih =>
    have hsq : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have h := mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg (geom z m))
    rw [triangle, geom, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_one]
    simp only [Complex.add_re, Complex.one_re, one_mul, Complex.conj_re, Nat.cast_succ]
    linarith

theorem power_lip (z w : ℂ) (hz : ‖z‖ ≤ 3/5) (hw : ‖w‖ ≤ 3/5) (n : ℕ) :
    ‖z^(n+1)-w^(n+1)‖ ≤ ((n:ℝ)+1)*(3/5)^n*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖z*(z^(n+1)-w^(n+1)) + (z-w)*w^(n+1)‖ := by
        congr 1
        rw [pow_succ z (n+1), pow_succ w (n+1)]
        ring
      _ ≤ ‖z*(z^(n+1)-w^(n+1))‖ + ‖(z-w)*w^(n+1)‖ := norm_add_le _ _
      _ ≤ 3/5 * (((n:ℝ)+1)*(3/5)^n*‖z-w‖) + ‖z-w‖*(3/5)^(n+1) := by
        rw [norm_mul, norm_mul, norm_pow]
        exact add_le_add (mul_le_mul hz ih (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _))
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

theorem decay {n : ℕ} (hn : 3 ≤ n) : ((n:ℝ)+1)*(3/5)^n < 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ, pow_succ]
    have h : ((n:ℝ)+1+1)*(3/5) ≤ n+1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3/5:ℝ)^n)]

def lacuna (m n : ℕ) (z : ℂ) : ℂ :=
  1 + ((m:ℂ)-2)*z - m*z^2 + z^(n+1)

theorem lacuna_small {z : ℂ} {m n : ℕ} (hm : 3 ≤ m) (_hn : 3 ≤ n)
    (hz : ‖z‖ ≤ 1) (hr : z.re < 0) (he : lacuna m n z = 0) : ‖z‖ ≤ 3/5 := by
  have hne : z ≠ 0 := by intro h; subst z; simp at hr
  have hs : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h : z⁻¹ + ((m:ℂ) - 2) - m*z = -(z^n) := by
    apply mul_right_cancel₀ hne
    unfold lacuna at he
    rw [pow_succ] at he
    rw [sub_mul, add_mul, inv_mul_cancel₀ hne]
    linear_combination he
  have h' : (z⁻¹ + ((m:ℂ) - 2) - m*z).re ≤ 1 := (congrArg Complex.re h).le.trans
    ((Complex.re_le_norm (-(z^n))).trans (by
      rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz))
  simp only [Complex.add_re, Complex.sub_re, Complex.inv_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, zero_mul, sub_zero] at h'
  by_contra! hi
  have hs' : 1 < (m:ℝ) * Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg ‖z‖)]
  have hdiv : (m:ℝ)*z.re < z.re/Complex.normSq z := by
    rw [lt_div_iff₀ hs]
    nlinarith [mul_lt_mul_of_neg_right hs' hr]
  linarith

theorem lacuna_unique {z w : ℂ} {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hr : z.re < 0) (hs : w.re < 0)
    (he : lacuna m n z = 0) (hf : lacuna m n w = 0) : z = w := by
  have h := power_lip z w (lacuna_small hm hn hz hr he) (lacuna_small hm hn hw hs hf) n
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hq : 1 ≤ ‖((m:ℂ)-2) - m*(z+w)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.re_ofNat, zero_mul, sub_zero]
    nlinarith
  have ha : z^(n+1) - w^(n+1) = -(((m:ℂ)-2) - m*(z+w)) * (z-w) := by
    unfold lacuna at he hf
    linear_combination he - hf
  rw [ha, norm_mul, norm_neg] at h
  by_contra hne
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right ((decay hn).trans_le hq)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

theorem lacuna_simple {z : ℂ} {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hz : ‖z‖ ≤ 1) (hr : z.re < 0) (he : lacuna m n z = 0) :
    ((m:ℂ)-2) - m*(2*z) + ((n:ℂ)+1)*z^n ≠ 0 := by
  have hs := lacuna_small hm hn hz hr he
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hq : 1 ≤ ‖((m:ℂ)-2) - m*(2*z)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    nlinarith
  intro h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_pow,
    ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ] at hq
  exact (not_lt_of_ge (hq.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hs n) (by positivity)))) (decay hn)

end Graviterra.Spectral

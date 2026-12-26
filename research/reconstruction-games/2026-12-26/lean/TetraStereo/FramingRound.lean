module
public import TetraStereo.IsolationBalance
public import TetraStereo.SpectralTwoSpectrum
public import TetraStereo.SpectralTwoOutside
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Graviterra · Approximating a row frame by matrices of odd determinant

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

theorem approximate (a : ℝ) :
    Tendsto (fun t : ℝ => (⌊a*t⌋:ℝ) / t) atTop (𝓝 a) := by
  have low : Tendsto (fun t : ℝ => a-t⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub tendsto_inv_atTop_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [le_div_iff₀ ht,sub_mul,inv_mul_cancel₀ ht.ne']
    linarith [Int.lt_floor_add_one (a*t)]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (div_le_iff₀ ht).mpr (Int.floor_le _)

def approx (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : Matrix (Fin d) (Fin d) ℤ :=
  1 + of (fun i j => 2*⌊M i j*t⌋)

theorem approximate_m (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    Tendsto (fun t => (approx M t i j:ℝ)/(2*t)) atTop (𝓝 (M i j)) := by
  let a : ℝ := (1 : Matrix (Fin d) (Fin d) ℤ) i j
  have h₁ : Tendsto (fun t : ℝ => a/2*t⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (a/2)
  have h₂ := h₁.add (approximate (M i j))
  rw [zero_add] at h₂
  refine h₂.congr' (Eventually.of_forall fun t => ?_)
  simp only [approx,Matrix.add_apply,of_apply,Int.cast_add,Int.cast_mul,Int.cast_ofNat,a]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring

theorem odd_det (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) : (approx M t).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  have e : f.mapMatrix (approx M t) = 1 := by
    ext i j
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [approx,f,Matrix.one_apply,h2,apply_ite Int.cast]
  intro bad
  have h := f.map_det (approx M t)
  rw [bad,map_zero,e,det_one] at h
  exact zero_ne_one h

end Graviterra.Isolation.Framing

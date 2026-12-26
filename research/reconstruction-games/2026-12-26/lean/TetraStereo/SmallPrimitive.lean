module
public import TetraStereo.SmallEncoding
public import Mathlib.RingTheory.Polynomial.Tower

@[expose] public noncomputable section
/-! Graviterra · Input heights for the polynomial-size theorems. -/
open Polynomial
namespace Graviterra.Absorption.Small

/-- An integer polynomial of the correct degree, with positive leading
coefficient, suffices. In particular this applies to the conventional
primitive integer minimal polynomial without any supplied denominator. -/
theorem source_of_height {α : ℝ} (ha : IsAlgebraic ℚ α) {F : ℤ[X]} {h : ℕ}
    (pos : 0 < F.leadingCoeff) (deg : F.natDegree = (minpoly ℚ α).natDegree)
    (root : aeval α F = 0) (ht : ∀ i, (F.coeff i).natAbs ≤ 2^h) :
    Source (minpoly ℚ α) h := by
  let a := algebraMap ℤ ℚ
  have inj : Function.Injective a := Int.cast_injective
  have e : aeval α (F.map a) = 0 := (aeval_map_algebraMap ℚ α F).trans root
  have m := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic ha.isIntegral) (minpoly.dvd ℚ α e)
    ((natDegree_map_eq_of_injective inj F).trans deg).le
  rw [leadingCoeff_map_of_injective inj] at m
  apply source_of_integral F F.leadingCoeff.natAbs
    (Int.natAbs_pos.mpr pos.ne') (ht F.natDegree) _ ht
  change F.map a = _
  rw [m,smul_eq_C_mul]
  have z : a F.leadingCoeff = (F.leadingCoeff.natAbs : ℚ) := by
    change (F.leadingCoeff : ℚ) = _
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos pos]
  rw [z]

end Graviterra.Absorption.Small

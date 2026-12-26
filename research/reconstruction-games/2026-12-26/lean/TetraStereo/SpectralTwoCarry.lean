module
public import TetraStereo.SpectralTwoPrice
public import Mathlib.Algebra.Ring.GeomSum

/-! # Graviterra. A triangular integer compressor for all rational exponents.
It uses one place-value expansion and a carry row for each block. -/
@[expose] public section
namespace Graviterra.Isolation
open Finset

variable {d k l : ℕ} {b : ℤ}

def prev (y : Fin k → ℤ) (i : Fin k) :=
  ∑ j, if j.val+1=i.val then y j else 0

def coeff (b : ℤ) (i : Fin k) (j : Fin l) : ℤ :=
  if k*j.val/l = i.val then b^(k*j.val%l) else 0

def pack (b : ℤ) (y : Fin k → ℤ) (z : Fin l → ℤ) (i : Fin k) : ℤ :=
  b^l * y i - prev y i + ∑ j, coeff b i j * z j

theorem pack_carry (D : ℤ) (y : Fin k → ℤ) :
    D^k ∣ ∑ i, D^i.val * (D*y i - prev y i) := by
  simp only [prev,mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm (s:=univ) (t:=univ),←sum_sub_distrib]
  apply dvd_sum
  intro j _
  by_cases h : j.val+1 < k
  · let v : Fin k := ⟨j.val+1,h⟩
    rw [sum_eq_single v]
    · simp [v,pow_succ,mul_assoc]
    · intro i _ hi
      have hne : j.val+1 ≠ i.val := fun e => hi (Fin.ext e.symm)
      simp [hne]
    · simp
  · have he : j.val+1 = k := by omega
    rw [sum_eq_zero]
    · rw [sub_zero,←mul_assoc,←pow_succ,he]
      exact dvd_mul_right _ _
    intro i _
    have hne : j.val+1 ≠ i.val := by omega
    simp [hne]

theorem pack_digits (b : ℤ) (z : Fin l → ℤ) (hk : 0 < k) :
    (∑ i : Fin k, (b^l)^i.val * ∑ j, coeff b i j*z j) =
      ∑ j, (b^k)^j.val*z j := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hl : 0 < l := Nat.zero_lt_of_lt j.isLt
  have hu : k*j.val/l < k := (Nat.div_lt_iff_lt_mul hl).mpr
    (Nat.mul_lt_mul_of_pos_left j.isLt hk)
  let i : Fin k := ⟨_,hu⟩
  rw [sum_eq_single i]
  · have he : l*(k*j.val/l)+k*j.val%l = k*j.val := Nat.div_add_mod _ _
    simp only [coeff,i,ite_true,←pow_mul,←mul_assoc,←pow_add,he]
  · intro a _ ha
    have hne : k*j.val/l ≠ a.val := fun e => ha (Fin.ext e.symm)
    simp [coeff,hne]
  · simp

theorem bounded_sum (N : ℤ) (hN : 0 < N) (z : Fin l → ℤ) (hz : ∀ i, |z i| < N) :
    |∑ j, N^j.val*z j| < N^l := by
  have he : (∑ j : Fin l, N^j.val*(N-1)) = N^l-1 := by
    rw [←sum_mul,Fin.sum_univ_eq_sum_range (fun i => N^i),geom_sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans_lt
  refine lt_of_le_of_lt (sum_le_sum (g:=fun j : Fin l => N^j.val*(N-1)) ?_) (by omega)
  intro j _
  rw [abs_mul,abs_of_pos (by positivity : 0 < N^j.val)]
  exact mul_le_mul_of_nonneg_left (by have := hz j; omega) (by positivity)

theorem pack_zero (y : Fin k → ℤ) (z : Fin l → ℤ) (hk : 0 < k)
    (hb : 0 < b) (hz : ∀ j, |z j| < b^k) :
    (∀ i, pack b y z i = 0) ↔ (∀ i, y i = 0) ∧ (∀ j, z j = 0) := by
  constructor
  · intro he
    have hu : (∑ i, (b^l)^i.val * pack b y z i) = 0 := by simp [he]
    simp only [pack,mul_add,sum_add_distrib] at hu
    rw [pack_digits b z hk] at hu
    have hd : (b^k)^l ∣ (∑ j, (b^k)^j.val*z j) := by
      rw [eq_neg_of_add_eq_zero_right hu,dvd_neg,←pow_mul, Nat.mul_comm, pow_mul]
      exact pack_carry _ _
    have hb' : 0 < b^k := by positivity
    have hz' : (∑ j, (b^k)^j.val*z j) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by have := abs_lt.mp (bounded_sum _ hb' z hz); omega)
    have hv := radix hb' z hz hz'
    refine ⟨?_,hv⟩
    intro i
    have hf (n : ℕ) : ∀ i : Fin k, i.val < n → y i = 0 := by
      induction n with
      | zero => intro i hi; omega
      | succ n ih =>
        intro i hi
        have hp : prev y i = 0 := by
          apply sum_eq_zero
          intro j _
          split
          · apply ih; omega
          · rfl
        have h := he i
        simp only [pack,hp,sub_zero,hv,mul_zero,sum_const_zero,add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hb.ne')
    exact hf k i i.isLt
  · rintro ⟨hy,hz⟩ i
    simp [pack,prev,hy,hz]

end Graviterra.Isolation

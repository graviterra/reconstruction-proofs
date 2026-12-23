module
public import TetraStereo.Midpoints
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Graviterra · Signed covariance for a zero-sum integer relation
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

At every sampled point, changing the sign of a nonzero integer flips the
centered fractional part. In the sum of covariances, all finite-grid error
terms together are a multiple of the square of the coefficient sum.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Circuit
open Finset
open scoped Classical
set_option maxHeartbeats 750000
namespace Midpoint
variable {M : ℕ}

def response (z : ℤ) (M k : ℕ) := Int.fract ((z:ℝ) * sample M k) - 1/2

lemma signed {z : ℤ} (nz : z ≠ 0) (hM : 0 < M) (dvd : z.natAbs ∣ M) :
    ∃ s : ℝ, s*s = 1 ∧ (z:ℝ) = s * z.natAbs ∧ 1 / (z:ℝ) = s * (1 / z.natAbs) ∧
      ∀ k, Int.fract ((z:ℝ) * sample M k) ≠ 0 ∧
        response z M k = s * wave z.natAbs M k := by
  have h := live (Int.natAbs_pos.mpr nz) hM dvd
  by_cases p : 0 < z
  · have eq : (z:ℝ) = (z.natAbs:ℝ) := by
      rw [← Int.cast_natCast]
      exact congrArg (fun a : ℤ => (a:ℝ)) (by omega)
    refine ⟨1,by simp,by rw [one_mul,eq],by rw [one_mul,eq],?_⟩
    intro k
    rw [response,eq,one_mul]
    exact ⟨h k,rfl⟩
  have eq : (z:ℝ) = -(z.natAbs:ℝ) := by
    exact_mod_cast (show z = -(z.natAbs:ℤ) by omega)
  refine ⟨-1,by simp,by rw [neg_one_mul,eq],by rw [eq,div_neg,neg_one_mul],?_⟩
  intro k
  rw [response,eq,neg_mul,Int.fract_neg (h k),wave]
  exact ⟨fun e => (h k) ((Int.fract_neg_eq_zero.mp) (by rw [Int.fract_neg (h k)];exact e)),
    by ring⟩

lemma signed_diag {z : ℤ} (nz : z ≠ 0) (hM : 0 < M) (dvd : z.natAbs ∣ M) :
    12 * (∑ k ∈ range M, response z M k * response z M k) =
      (M:ℝ) - (z:ℝ)^2 / M := by
  obtain ⟨s,unit,eq,_,val⟩ := signed nz hM dvd
  have same (k : ℕ) (_ : k ∈ range M) : response z M k * response z M k =
      wave z.natAbs M k * wave z.natAbs M k := by
    rw [(val k).2,mul_mul_mul_comm,unit,one_mul]
  rw [sum_congr rfl same,diagonal (Int.natAbs_pos.mpr nz) hM dvd,eq,mul_pow,
    sq s,unit,one_mul]

lemma signed_pair {z v : ℤ} (nz : z ≠ 0) (nv : v ≠ 0)
    (cop : Nat.Coprime z.natAbs v.natAbs)
    (hM : 0 < M) (dz : z.natAbs ∣ M) (dv : v.natAbs ∣ M) :
    12 * (∑ k ∈ range M, response z M k * response v M k) =
      (M:ℝ) * (1 / z * (1 / v)) - (z:ℝ) * v / M := by
  obtain ⟨s,_,ez,rz,f⟩ := signed nz hM dz
  obtain ⟨t,_,ev,rv,g⟩ := signed nv hM dv
  have same (k : ℕ) (_ : k ∈ range M) : response z M k * response v M k =
      s*t*(wave z.natAbs M k * wave v.natAbs M k) := by
    rw [(f k).2,(g k).2,mul_mul_mul_comm]
  rw [sum_congr rfl same,← mul_sum,mul_left_comm,pair (Int.natAbs_pos.mpr nz)
    (Int.natAbs_pos.mpr nv) cop hM (cop.mul_dvd_of_dvd_of_dvd dz dv),rz,rv,ez,ev]
  ring

variable {I : Type} [Fintype I]

lemma correction (x : I → ℝ) (zero : ∑ i, x i = 0) (M : ℝ) :
    (∑ i, ∑ j, (M * (1 / x i * (1 / x j) + if i = j then 1 - 1 / (x i)^2 else 0)
      - x i * x j / M)) =
    M * ((Fintype.card I:ℝ) + (∑ i, 1 / x i)^2 - ∑ i, 1 / (x i)^2) := by
  simp only [sum_sub_distrib,← mul_sum,← sum_div,sum_add_distrib,sum_ite_eq,mem_univ,
    ite_true,zero,mul_zero,zero_div,sub_zero,← sum_mul,sum_const,
    card_univ,nsmul_eq_mul,mul_one]
  ring

lemma expand (u : I → ℕ → ℝ) (M : ℕ) :
    12 * (∑ k ∈ range M, (∑ i, u i k)^2) =
      ∑ i, ∑ j, 12 * (∑ k ∈ range M, u i k * u j k) := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => by rw [mul_comm (u j k)]))

end Midpoint
open Midpoint

theorem covariance {I : Type} [Fintype I] (c : I → ℤ) (nz : ∀ i, c i ≠ 0)
    (zero : ∑ i, c i = 0) (cop : ∀ i j, i ≠ j → Nat.Coprime (c i).natAbs (c j).natAbs)
    (C : ℝ) (sq : ∀ x : ℝ, (∀ i, Int.fract ((c i : ℝ) * x) ≠ 0) →
      4 * ((∑ i, Int.fract ((c i : ℝ) * x)) - (Fintype.card I : ℝ) / 2)^2 = C) :
    3 * C = (Fintype.card I : ℝ) + (∑ i, 1 / (c i : ℝ))^2 - ∑ i, 1 / (c i : ℝ)^2 := by
  let M := ∏ i, (c i).natAbs
  have hM : 0 < M := prod_pos (fun i _ => Int.natAbs_pos.mpr (nz i))
  have d (i : I) : (c i).natAbs ∣ M := dvd_prod_of_mem _ (mem_univ i)
  let u (i : I) := response (c i) M
  have const (k : ℕ) (_ : k ∈ range M) : 12 * (∑ i, u i k)^2 = 3*C := by
    have full (i : I) : Int.fract ((c i:ℝ) * sample M k) ≠ 0 := by
      obtain ⟨_,_,_,_,h⟩ := signed (nz i) hM (d i)
      exact (h k).1
    rw [← sq _ full]
    simp only [u,response,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  have all (i j : I) : 12 * (∑ k ∈ range M, u i k * u j k) =
      (M:ℝ) * (1 / (c i:ℝ) * (1 / (c j:ℝ)) +
        if i = j then 1 - 1 / (c i:ℝ)^2 else 0)
      - (c i:ℝ) * (c j:ℝ) / M := by
    by_cases e : i = j
    · subst j
      rw [signed_diag (nz i) hM (d i),ite_eq_left rfl,← pow_two (1 / (c i:ℝ)),div_pow]
      ring
    rw [ite_eq_right e,add_zero]
    exact signed_pair (nz i) (nz j) (cop i j e) hM (d i) (d j)
  have cancel : (∑ i, (c i:ℝ)) = 0 := by exact_mod_cast zero
  apply mul_left_cancel₀ (Nat.cast_pos (α:=ℝ) |>.mpr hM).ne'
  rw [← correction _ cancel]
  simp_rw [← all]
  rw [← expand,mul_sum,sum_congr rfl const,sum_const,card_range,nsmul_eq_mul]

#print axioms covariance
end Graviterra.Circuit
end

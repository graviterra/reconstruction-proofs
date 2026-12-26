module
public import TetraStereo.AsymptoticLifting
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {A : I → J → ℝ} {b : I → ℝ} {k : ℕ}

theorem eval_near (A : I → J → ℝ) {ε : ℝ} (hp : 0 ≤ ε)
    (ne : ∀ j, |x j - y j| ≤ ε) (i : I) :
    |evalR A x i - evalR A y i| ≤ size A * ε := by
  have h := growth A (x-y) zero_le_one hp (fun j => by simpa using ne j) i
  simpa [evalR,mul_sub,sum_sub_distrib] using h

theorem lift_real (hn : 0 < n) (realize : ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧
    ∀ i, b i ≤ evalR A z i) : Lifts A b n k := by
  obtain ⟨z,hz,rz⟩ := realize
  have hs := size_one A
  let Z := ∑ j, z j
  have zp : 0 ≤ Z := sum_nonneg fun j _ => hz j
  refine ⟨size A + Z,by linarith,fun δ η hd he hp hu u nn ker _ => ?_⟩
  have hle := he.trans (mul_le_of_le_one_right hp.le (pow_le_one₀ hp.le hu))
  have le := hle.trans hu
  let v : J → ℝ := (δ^(n+1))⁻¹ • u + (δ^n)⁻¹ • z
  let w (j) : ℝ := ⌊v j⌋₊
  have e (j) : |w j - v j| ≤ 1 := by
    have pos : 0 ≤ v j := add_nonneg (mul_nonneg (by positivity) (nn j))
      (mul_nonneg (by positivity) (hz j))
    exact abs_sub_le_iff.mpr ⟨by unfold w;linarith [Nat.floor_le pos],
      by unfold w;linarith [Nat.lt_floor_add_one (v j)]⟩
  have small : δ^n ≤ η := le_trans (pow_le_pow_of_le_one hd.le le hn)
    (by simpa using hle)
  have small' := (pow_le_pow_of_le_one hd.le le (Nat.le_succ n)).trans small
  refine ⟨w,fun j => ⟨_,rfl⟩,fun j => ?_,fun i => ?_⟩
  · have eq : δ^(n+1)*v j = u j + δ*z j := by
      simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp;ring
    have ez : |δ*z j| ≤ Z*η := by
      rw [abs_of_nonneg (mul_nonneg hd.le (hz j)),mul_comm]
      exact mul_le_mul (single_le_sum (fun j _ => hz j) (mem_univ _)) hle hd.le zp
    rw [show δ^(n+1)*w j-u j = δ^(n+1)*(w j-v j)+δ*z j by linarith]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (pow_nonneg hd.le _),add_mul]
    exact add_le_add ((mul_le_of_le_one_right (pow_nonneg hd.le _) (e j)).trans
      (small'.trans (le_mul_of_one_le_left hp.le hs))) ez
  have eq : δ^n*evalR A v i = evalR A z i := by
    rw [eval_plus,eval_scale,ker,Pi.zero_apply,mul_zero,zero_add,eval_scale,
      ←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have g : evalR A v i - evalR A w i ≤ size A := by
    have a := eval_near A zero_le_one e i
    rw [abs_sub_comm,mul_one] at a
    exact (le_abs_self _).trans a
  have d : δ^n*size A ≤ (size A+Z)*η := by
    rw [mul_comm];exact mul_le_mul (le_add_of_nonneg_right zp) small (by positivity) (by linarith)
  linarith [rz i,mul_le_mul_of_nonneg_left g (pow_nonneg hd.le n)]

theorem lift_correct (ha : IsAlgebraic ℚ r) (mem : ∀ i j, A i j ∈ ℚ⟮r⟯)
    (f : Correct A M n b) : Lifts A b n ((minpoly ℚ r).natDegree - 1) := by
  unfold Correct at f
  split at f
  next h => subst n;exact lift_last ha mem f
  next h => exact lift_real (Nat.pos_of_ne_zero h) f


end Graviterra.Capped.Peel

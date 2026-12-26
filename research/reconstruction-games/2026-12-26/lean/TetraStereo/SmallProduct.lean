module
public import TetraStereo.SmallTau

@[expose] public section
/-! Graviterra · Product control for the scalar balancing equation. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


theorem prod_variation {r : ℝ} (t : Fin n → ℂ) (hr : r ≤ 1) (ht : ∀ i, ‖t i‖ ≤ r)
    (s : Finset (Fin n)) :
    ‖(∏ i ∈ s, (1-t i)) - 1‖ ≤ (2^s.card - 1)*r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [prod_insert h,card_insert_of_notMem h,pow_succ]
    let v := ∏ i ∈ s, (1-t i)
    have hn : ‖1-t a‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [norm_one]
      linarith [ht a])
    change ‖(1-t a)*v - 1‖ ≤ _
    rw [show (1-t a)*v - 1 = (1-t a)*(v-1)-t a by ring]
    apply le_trans (norm_sub_le _ _)
    rw [norm_mul]
    apply le_trans (add_le_add (mul_le_mul hn ih (norm_nonneg _) (by norm_num)) (ht a))
    exact le_of_eq (by ring)

theorem nodes_bound {d : Fin n → ℂ} {M e b u : ℝ}
    (hd : ∀ i, ‖d i‖ ≤ M) (he : 0 ≤ e)
    (hb : 0 ≤ b) (hb' : b ≤ 2*e) (hb1 : b ≤ 1/2)
    (hu : 1/2 ≤ u) (i) :
    ‖nodes d b u i‖ ≤ 4*e*(2*M+1) := by
  have hu' : 0 < u := by linarith
  have ht : 0 < 1-b := by linarith
  rw [nodes,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hb ht.le)]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · rw [div_le_iff₀ ht]
    nlinarith
  · apply le_trans (norm_sub_le _ _)
    rw [norm_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu']
    have _ := (norm_nonneg _).trans (hd i)
    exact add_le_add_left ((div_le_iff₀ hu').mpr (by nlinarith [hd i])) _

theorem tiny (B : Scale (n+1)) (k : ℕ) :
    (2:ℝ)^n * (4*(B.w (k+1))⁻¹*(2*B.w k+1)) ≤ 1/8 := by
  have ht : 32 * 2^n * (2*B.w k+1) ≤ B.w (k+1) := by
    have h1 : 32 ≤ B.w k ^ 5 := by
      exact le_trans (by norm_num : (32:ℝ) ≤ 2^5)
        (pow_le_pow_left₀ (by norm_num) (B.lo k) 5)
    have h2 : 2*B.w k+1 ≤ B.w k ^ 3 := by
      have h := B.lo k
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (B.w k))]
    have hk := B.pos k
    apply le_trans (mul_le_mul (mul_le_mul h1
      (pow_le_pow_left₀ (by norm_num) (B.lo k) n) (by positivity) (by positivity)) h2
        (by linarith [B.lo k]) (by positivity))
    rw [←pow_add,←pow_add]
    exact B.power _ (by omega)
  have hp := B.pos (k+1)
  field_simp
  linarith

structure Regular (B : Scale (n+1)) (k : ℕ) (e : ℝ) : Prop where
  small : Construction.Small n e 1
  half : e ≤ 1/2
  halfn : n*e ≤ 1/2
  low : 1 ≤ B.w k*e

theorem reduced (B : Scale (n+1)) (k : ℕ) : Regular B (k+1) (B.w (k+1))⁻¹ := by
  have hp := B.pos (k+1)
  have h : (B.w (k+1))⁻¹ ≤ 1/2 := by rw [←one_div]; gcongr;exact B.lo _
  have ht : (n:ℝ)*(B.w (k+1))⁻¹ ≤ 1/2 := by
    rw [←div_eq_mul_inv,div_le_iff₀ hp]
    have hx := B.dim k
    push_cast at hx
    linarith [B.twice k]
  exact ⟨⟨inv_pos.mpr hp,by linarith,by linarith,by linarith⟩,h,ht,
    (mul_inv_cancel₀ hp.ne').symm.le⟩

theorem Regular.beta_bounds {e : ℝ} (h : Regular B k e) :
    e/2 ≤ beta n e ∧ beta n e ≤ 2*e := by
  have hp := h.small.1
  have hn := h.halfn
  have hq := h.half
  have he := sub_nonneg.mpr h.small.2.1.le
  have h1 : 1 ≤ 1+n*e*(1-e) := by simp only [le_add_iff_nonneg_right];positivity
  have h2 : 1+n*e*(1-e) ≤ 2 := by nlinarith [mul_nonneg (show 0 ≤ n*e by positivity) hp.le]
  have h3 := zero_lt_one.trans_le h1
  unfold beta
  rw [le_div_iff₀ h3,div_le_iff₀ h3]
  constructor <;> nlinarith

end Graviterra.Absorption.Small

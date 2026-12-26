module
public import TetraStereo.PrecisionCurve
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}


theorem limited {f : ℝ → ℝ} (h : MeromorphicAt f 0) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ a in 𝓝[>] (0:ℝ), |f a| ≤ (a⁻¹)^(p+1) := by
  obtain ⟨e,he⟩ := h
  have hz : Tendsto (fun t : ℝ => t * ((t - 0)^e • f t)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (tendsto_id.mul he.continuousAt.tendsto).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa using ht
  filter_upwards [eventually_ge_atTop e] with p hp
  filter_upwards [hz.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),
      self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with a ht ha h1
  change 0 < a at ha
  have ll : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.mpr h1.le
  apply le_trans _ (pow_le_pow_right₀ ll (Nat.succ_le_succ hp))
  rw [inv_pow,←one_div,le_div_iff₀ (by positivity)]
  simp only [sub_zero,smul_eq_mul,abs_mul,abs_pow,abs_of_pos ha] at ht
  rw [pow_succ]
  linarith

theorem sized {I : Type} [Finite I] {f : ℝ → I → ℝ}
    (h : ∀ i, MeromorphicAt (fun a => f a i) 0) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, |f a i| ≤ (a⁻¹)^(p+1) := by
  simp only [eventually_all]
  exact fun i => limited (h i)

def scale (m p : ℕ) (a : ℝ) (ha : 2 ≤ a⁻¹) (hm : (m:ℝ) ≤ a⁻¹) : Scale m where
  w i := (a⁻¹)^((p+1)*(8*(m+1))^i)
  lo i := ha.trans (le_self_pow₀ (by linarith) (by positivity))
  dim i := hm.trans (le_self_pow₀ (by linarith) (by positivity))
  up i := by rw [← pow_mul,pow_succ (8*(m+1)),mul_assoc]

theorem ready (m : ℕ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), 2 ≤ a⁻¹ ∧ (m:ℝ) ≤ a⁻¹ :=
  (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop _)).and
    (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop _))

theorem limited_obs {T : ℝ → Mat n ℝ} (h : reg T) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ a in 𝓝[>] (0:ℝ), (obs (T a)).det ≠ 0 →
      1 ≤ (a⁻¹)^(p+1)*|(obs (T a)).det| := by
  filter_upwards [limited h.observe.determinant.inv] with p hp
  filter_upwards [hp] with a ha h0
  rw [Pi.inv_apply,abs_inv,←one_div,div_le_iff₀ (abs_pos.mpr h0)] at ha
  exact ha

end Graviterra.Construction.Precision

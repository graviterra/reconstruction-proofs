module
public import TetraStereo.HubRotation
/-! Graviterra · The integer penalty in the hub example of ONE. -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Capped.Hub
variable {k : ℕ} {r t δ a z ε : ℝ}

theorem Root.main_eq (h : Root k r) : k*r*main k r + k*r*main k r = 1+k*r := by
  have := h.size
  have := h.pos
  have e : main k r * (k*(r+r)) = 1+k*r := div_mul_cancel₀ _ (by positivity)
  linarith

theorem Root.interval (h : Root k r) : 0 < main k r ∧ main k r ≤ 1 := by
  have hk : (1:ℝ) ≤ k := by exact_mod_cast h.size
  have := h.pos
  have u : 1 ≤ k*r := by
    have e : (k*r)*(k*r) = k := by linarith [congrArg (fun z : ℝ => k*z) h.id]
    nlinarith [show 0 ≤ k*r by positivity]
  have := h.size
  exact ⟨by unfold main;positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem Root.upper (h : Root k r) (hi : Irrational r) (hp : 0 < ε) :
    ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ r →
      δ*W k (r-δ) ≤ lead k r + (1+k*r)*ε + C*δ := by
  let z := 1-main k r
  have hz : 0 ≤ z := sub_nonneg.mpr h.interval.2
  obtain ⟨B,hB⟩ := adjust h.pos hi hp hz
  refine ⟨(1+k*r)*B+k*(z+ε),fun δ hd hr => ?_⟩
  have h₀ := h.interval.1
  have hrp := h.pos
  obtain ⟨n,y,hn,hu,hl,hy⟩ := hB ((main k r+ε)/δ) (by positivity)
  have a := (div_le_iff₀ hd).mp hn
  have b : (n:ℝ)*δ ≤ main k r+ε+B*δ := by
    have l : (n:ℝ)-B ≤ (main k r+ε)/δ := by linarith
    linarith [(le_div_iff₀ hd).mp l]
  have hv : HubWin k (r-δ) n y := by
    refine ⟨by positivity,by positivity,?_,by unfold z at hl; linarith⟩
    have id : (k:ℝ)*r*r*n = n := by rw [h.id,one_mul]
    have u := mul_le_mul_of_nonneg_left a (show 0 ≤ (k:ℝ)*r by positivity)
    have v := mul_le_mul_of_nonneg_left hy (show 0 ≤ (k:ℝ)*r by positivity)
    have w := mul_le_mul_of_nonneg_left (hz.trans hl) (show 0 ≤ (k:ℝ)*δ by positivity)
    unfold z at v
    linarith [h.main_eq]
  have hc : (W k (r-δ):ℝ) ≤ n+k*(y:ℝ) := by exact_mod_cast (cheap hv)
  unfold lead
  linarith [mul_le_mul_of_nonneg_left hc hd.le,
    mul_le_mul_of_nonneg_left b (show 0 ≤ 1+k*r by positivity),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ δ*k by positivity)]

theorem Root.irrational_limit (h : Root k r) (hi : Irrational r) :
    Tendsto (fun δ => δ*W k (r-δ)) (𝓝[>] 0) (𝓝 (lead k r)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [near h.pos,h.real_limit.eventually (lt_mem_nhds hb)] with δ he hd
    exact lt_of_lt_of_le hd (mul_le_mul_of_nonneg_left (h.lower he.2.1 he.2.2) he.1.le)
  intro b hb
  have := h.pos
  let ε := (b-lead k r)/(2*(1+k*r))
  have hp : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨C,hC⟩ := h.upper hi hp
  have hu : ContinuousAt (fun δ : ℝ => lead k r + (1+k*r)*ε + C*δ) 0 := by fun_prop
  have g : lead k r + (1+k*r)*ε + C*0 < b := by
    have e : ε*(2*(1+k*r)) = b-lead k r := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [near h.pos,(hu.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds g)]
    with δ he hd
  exact lt_of_le_of_lt (hC δ he.1 (sub_nonneg.mp he.2.1)) hd

theorem root_sqrt (hk : 0 < k) : Root k (Real.sqrt (k:ℝ))⁻¹ := by
  constructor
  · positivity
  rw [mul_assoc,←mul_inv,Real.mul_self_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

theorem nonsquare (hk : 0 < k) (ns : ¬IsSquare k) :
    let r := (Real.sqrt (k:ℝ))⁻¹
    Tendsto (fun δ => δ*W k (r-δ)) (𝓝[>] 0) (𝓝 (lead k r)) ∧
    Tendsto (fun δ => δ*Q k (r-δ)) (𝓝[>] 0) (𝓝 (lead k r)) :=
  ⟨(root_sqrt hk).irrational_limit (irrational_sqrt_natCast_iff.mpr ns).inv,
    (root_sqrt hk).real_limit⟩

end Graviterra.Capped.Hub

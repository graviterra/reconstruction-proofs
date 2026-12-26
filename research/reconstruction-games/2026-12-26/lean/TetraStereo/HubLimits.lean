module
public import TetraStereo.HubReal
/-! Graviterra · The integer penalty in the hub example of ONE. -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Capped.Hub
variable {k : ℕ} {r t δ a z ε : ℝ}

theorem cheap {n y : ℕ} (h : HubWin k t n y) : W k t ≤ n+k*y :=
  Nat.sInf_le (s:={T | allowed k t T}) ⟨n,y,le_rfl,h⟩

theorem near (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ 0 ≤ r-δ ∧ r-δ < r := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with δ (h : 0 < δ) (l : δ < r)
  exact ⟨h,by linarith,by linarith⟩

theorem Root.real_limit (h : Root k r) :
    Tendsto (fun δ => δ*Q k (r-δ)) (𝓝[>] 0) (𝓝 (lead k r)) := by
  have hr := h.pos
  have hk := h.size
  let u (δ : ℝ) := k*δ + (1+k*(r-δ))*((1+k*(r-δ))/(k*(r+(r-δ))))
  have hu : ContinuousAt u 0 := by
    unfold u
    have e : (k:ℝ)*(r+(r-0)) ≠ 0 := by rw [sub_zero];positivity
    fun_prop (disch := assumption)
  have e : u 0 = lead k r := by simp [u,lead,main]
  rw [← e]
  apply (hu.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [near hr] with δ he
  have := he.1
  have g := he.2.1
  have f : 1-k*(r-δ)*(r-δ) = k*(r+(r-δ))*δ := by linarith [h.id]
  unfold Q center u
  rw [f]
  have hn : (k:ℝ)*(r+(r-δ)) ≠ 0 := by positivity
  field_simp

theorem four : Root 4 (1/2) := ⟨by norm_num,by norm_num⟩

theorem four_estimate (hd : 0 < δ) (lt : δ ≤ 1/2) :
    (1+4*(1/2-δ))*(1-δ) ≤ δ*W 4 (1/2-δ) ∧ δ*W 4 (1/2-δ) ≤ 3+6*δ := by
  constructor
  · obtain ⟨n,y,hn,_,_,hh,hl⟩ := four.feasible (t:=1/2-δ) (by linarith) (by linarith)
    norm_num at hh
    have hz : 1-δ ≤ δ*n := by
      rcases le_or_gt (2*y) n with h|h
      · have e : (2:ℝ)*y ≤ n := by exact_mod_cast h
        linarith
      have e : (n:ℝ)+1 ≤ 2*y := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ 1/2-δ by linarith)]
    have he : (n:ℝ)+4*y ≤ W 4 (1/2-δ) := by exact_mod_cast hn
    have hg : (1+4*(1/2-δ))*n ≤ (W 4 (1/2-δ):ℝ) := by linarith
    linarith [mul_le_mul_of_nonneg_left hg hd.le,
      mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+4*(1/2-δ) by linarith)]
  let D := ⌈1/(2*δ)⌉₊
  have hD : 1 ≤ (D:ℝ)*(2*δ) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hv : W 4 (1/2-δ) ≤ 2*D+4*D := by
    apply cheap
    unfold HubWin
    push_cast
    exact ⟨by positivity,by positivity,by linarith,by linarith⟩
  have hu : (W 4 (1/2-δ):ℝ) ≤ 2*D+4*D := by exact_mod_cast hv
  have hf : (D:ℝ)-1 < 1/(2*δ) := by
    linarith [show (D:ℝ) < 1/(2*δ)+1 from Nat.ceil_lt_add_one (by positivity)]
  linarith [(lt_div_iff₀ (by positivity)).mp hf,mul_le_mul_of_nonneg_left hu hd.le]


theorem integer_limit :
    Tendsto (fun δ => δ*W 4 (1/2-δ)) (𝓝[>] 0) (𝓝 3) := by
  have h := (near (by norm_num : (0:ℝ) < 1/2)).mono (fun δ h =>
    four_estimate h.1 (sub_nonneg.mp h.2.1))
  have l : ContinuousAt (fun δ : ℝ => (1+4*(1/2-δ))*(1-δ)) 0 := by fun_prop
  have u : ContinuousAt (fun δ : ℝ => 3+6*δ) 0 := by fun_prop
  have L := l.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have U := u.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  norm_num at L U
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L U (h.mono fun _ e => e.1)
    (h.mono fun _ e => e.2)

theorem ratio :
    Tendsto (fun δ => W 4 (1/2-δ) / Q 4 (1/2-δ)) (𝓝[>] 0) (𝓝 (4/3)) := by
  have L := four.real_limit
  norm_num [lead, main] at L
  have e := integer_limit.div L (by norm_num)
  norm_num at e
  apply e.congr'
  filter_upwards [self_mem_nhdsWithin] with δ (h : 0 < δ)
  exact mul_div_mul_left _ _ h.ne'

end Graviterra.Capped.Hub

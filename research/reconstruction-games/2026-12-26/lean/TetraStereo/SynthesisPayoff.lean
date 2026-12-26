module
public import TetraStereo.SynthesisTerminal

@[expose] public section
/-! Graviterra · Absolute convergence of the expected terminal reward. -/
noncomputable section
namespace Graviterra.Absorption.Game
open Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] (G : Game I J) (r : Row I J) (c : Col I J)


theorem joint_mass_bound (x : Mix I) (y : Mix J) {f g : I → J → ℝ} {M : ℝ}
    (e : ∀ i j, |f i j| ≤ M*g i j) : |joint x y f| ≤ M*joint x y g := by
  unfold joint
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j _ => ?_
  have non := mul_nonneg (x.nonneg i) (y.nonneg j)
  rw [abs_mul,abs_of_nonneg non,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (e i j) non

theorem rewardAt_bound {M : ℝ} (e : ∀ i j, |(G.reward i j:ℝ)| ≤ M)
    (h : Hist I J) (k : ℕ) : |G.rewardAt r c h k| ≤ M*G.hit r c h k := by
  induction k generalizing h with
  | zero =>
    rw [rewardAt,first,hit,first]
    apply joint_mass_bound
    intro i j
    split <;> simp [e]
  | succ k ih =>
    rw [rewardAt,first,hit,first]
    apply joint_mass_bound
    intro i j
    split
    · exact ih _
    · simp

theorem rewardAt_summable (h : Hist I J) : Summable (G.rewardAt r c h) := by
  let M := ∑ i, ∑ j, |(G.reward i j:ℝ)|
  have b (i : I) (j : J) : |(G.reward i j:ℝ)| ≤ M := by
    refine (single_le_sum (f:=fun j => |(G.reward i j:ℝ)|)
      (fun j _ => abs_nonneg _) (mem_univ j)).trans ?_
    exact single_le_sum (f:=fun i => ∑ j, |(G.reward i j:ℝ)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  apply Summable.of_norm_bounded ((G.hit_summable r c h).mul_left M)
  simpa only [Real.norm_eq_abs] using G.rewardAt_bound r c b h

/-- No term is assigned to histories which continue forever. -/
def terminalPayoff (h : Hist I J) := ∑' k, G.rewardAt r c h k

theorem stage_terminal (h : Hist I J) :
    Tendsto (fun n => G.stage r c n h) atTop (𝓝 (G.terminalPayoff r c h)) := by
  have e (n : ℕ) : (∑ k ∈ range n, G.rewardAt r c h k) = G.stage r c n h := by
    simp only [rewardAt_eq]
    rw [sum_range_sub (fun k => G.stage r c k h),stage,sub_zero]
  simpa only [e,terminalPayoff] using (G.rewardAt_summable r c h).hasSum.tendsto_sum_nat

theorem mass_limit (h : Hist I J) :
    Tendsto (fun k => G.survival r c k h) atTop (𝓝 (1-∑' k, G.hit r c h k)) := by
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub (G.hit_summable r c h).hasSum.tendsto_sum_nat
  simpa [hit_sum] using H

variable {G r c} {α q : ℝ}
theorem Control.stop (hc : G.Control r c α q) (h : Hist I J) :
    HasSum (G.hit r c h) 1 ∧ G.terminalPayoff r c h = α := by
  have l : Tendsto (fun n => G.survival r c n h) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc.nonneg hc.lt)
      (fun n => (hc.tail n h).1) (fun n => (hc.tail n h).2)
  have e := sub_eq_zero.mp (tendsto_nhds_unique (G.mass_limit r c h) l)
  exact ⟨e.symm ▸ (G.hit_summable r c h).hasSum,
    tendsto_nhds_unique (G.stage_terminal r c h) (hc.limit h)⟩

end Graviterra.Absorption.Game

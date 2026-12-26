module
public import TetraStereo.GameUniform
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Graviterra · The normalized series and its exact one-step recursion. -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Absorption.Game

variable {I J : Type} [Fintype I] [Fintype J]
variable (G : Game I J) (r : Row I J) (c : Col I J) {δ : ℝ}

def rewardBound := ∑ i, ∑ j, |(G.reward i j : ℝ)|

theorem bound_nonneg : 0 ≤ G.rewardBound :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem reward_le (i : I) (j : J) : |(G.reward i j:ℝ)| ≤ G.rewardBound := by
  unfold rewardBound
  exact (single_le_sum (f:=fun j => |(G.reward i j:ℝ)|)
    (fun _ _ => abs_nonneg _) (mem_univ j)).trans (single_le_sum
      (f:=fun i => ∑ j, |(G.reward i j:ℝ)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))

theorem joint_bound (x : Mix I) (y : Mix J) (f : I → J → ℝ) {B : ℝ}
    (h : ∀ i j, |f i j| ≤ B) : |joint x y f| ≤ B := by
  rw [abs_le]
  exact ⟨(joint_const x y (-B)).symm.le.trans
      (joint_mono _ _ _ _ fun i j => (abs_le.mp (h i j)).1),
    (joint_mono x y f (fun _ _ => B) fun i j => (abs_le.mp (h i j)).2).trans
      (joint_const x y B).le⟩

theorem stage_bound (k : ℕ) (h : Hist I J) : |G.stage r c k h| ≤ G.rewardBound := by
  induction k generalizing h with
  | zero => simpa [stage] using G.bound_nonneg
  | succ k ih =>
    rw [stage]
    apply joint_bound
    intro i j
    split
    · exact ih _
    · exact G.reward_le i j

theorem weight_sum (hd : 0 < δ) (h1 : δ ≤ 1) :
    HasSum (fun k : ℕ => δ * (1-δ)^k) 1 := by
  have g := (hasSum_geometric_of_lt_one (sub_nonneg.mpr h1)
    (show 1-δ < 1 by linarith)).mul_left δ
  rwa [sub_sub_cancel,mul_inv_cancel₀ hd.ne'] at g

def payoff (δ : ℝ) (h : Hist I J) := ∑' k, G.paid r c δ h k

theorem paid_bound (hd : 0 < δ) (h1 : δ ≤ 1) (h : Hist I J) :
    Summable (G.paid r c δ h) ∧ |G.payoff r c δ h| ≤ G.rewardBound := by
  have hs := (weight_sum hd h1).mul_right G.rewardBound
  rw [one_mul] at hs
  have dom (k : ℕ) : ‖G.paid r c δ h k‖ ≤ δ * (1-δ)^k * G.rewardBound := by
    have hp := mul_nonneg hd.le (pow_nonneg (sub_nonneg.mpr h1) k)
    rw [Real.norm_eq_abs,paid,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (G.stage_bound r c _ h) hp
  exact ⟨Summable.of_norm_bounded hs.summable dom,
    by simpa only [Real.norm_eq_abs,payoff] using tsum_of_norm_bounded hs dom⟩

theorem series_joint (x : Mix I) (y : Mix J) (f : I → J → ℕ → ℝ) (g : I → J → ℝ)
    (h : ∀ i j, HasSum (f i j) (g i j)) :
    HasSum (fun k => joint x y (fun i j => f i j k)) (joint x y g) := by
  unfold joint
  exact hasSum_sum fun i _ => hasSum_sum fun j _ =>
    (h i j).mul_left (x.p i * y.p j)

def stepReward (δ : ℝ) (h : Hist I J) (i : I) (j : J) (k : ℕ) :=
  δ * (1-δ)^k * (if G.loop i j then G.stage r c k ((i,j)::h) else (G.reward i j:ℝ))

theorem step_sum (hd : 0 < δ) (h1 : δ ≤ 1) (h : Hist I J) (i : I) (j : J) :
    HasSum (G.stepReward r c δ h i j)
      (if G.loop i j then (1-δ)*G.payoff r c δ ((i,j)::h) else (G.reward i j:ℝ)) := by
  by_cases e : G.loop i j
  · rw [ite_eq_left e,← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,stepReward,e,↓reduceIte,stage.eq_1,mul_zero,sub_zero]
    have hs := (G.paid_bound r c hd h1 ((i,j)::h)).1.hasSum.mul_left (1-δ)
    apply hs.congr_fun
    intro k
    simp only [paid,pow_succ]
    ring
  · unfold stepReward
    simpa only [e,↓reduceIte,one_mul] using (weight_sum hd h1).mul_right (G.reward i j:ℝ)

theorem payoff_rec (hd : 0 < δ) (h1 : δ ≤ 1) (h : Hist I J) :
    G.payoff r c δ h = joint (r h) (c h) (fun i j =>
      if G.loop i j then (1-δ) * G.payoff r c δ ((i,j)::h) else (G.reward i j:ℝ)) := by
  apply HasSum.tsum_eq
  apply (series_joint (r h) (c h) _ _ (G.step_sum r c hd h1 h)).congr_fun
  intro k
  simp only [paid,stage,joint,stepReward,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Graviterra.Absorption.Game

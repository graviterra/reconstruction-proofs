module
public import TetraStereo.BellmanSeries

/-! Graviterra · Discounted saddle points secure the infinite series against behavioral play. -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Absorption.Game

variable {I J : Type} [Fintype I] [Fintype J]
variable {G : Game I J} {δ z : ℝ} {x : Mix I} {y : Mix J}

def nextValue (G : Game I J) (δ z : ℝ) (i : I) (j : J) :=
  if G.loop i j then (1-δ)*z else (G.reward i j:ℝ)

theorem joint_shift (x : Mix I) (y : Mix J) (f : I → J → ℝ) (s : ℝ) :
    joint x y (fun i j => f i j+s) = joint x y f+s := by
  conv_rhs => rhs; rw [← joint_const x y s]
  simp only [joint,mul_add,sum_add_distrib]

theorem next_joint (G : Game I J) (x : Mix I) (y : Mix J) (δ z : ℝ) :
    joint x y (G.nextValue δ z) = joint x y (G.gap ((1-δ)*z)) + (1-δ)*z := by
  rw [← joint_shift]
  congr 1
  funext i j
  unfold nextValue gap
  split <;> ring

theorem DiscountSaddle.steps (H : G.DiscountSaddle δ z x y) (a : Mix I) (b : Mix J) :
    z ≤ joint x b (G.nextValue δ z) ∧ joint a y (G.nextValue δ z) ≤ z := by
  rw [next_joint,next_joint]
  have lo : δ*z ≤ joint x b (G.gap ((1-δ)*z)) := by
    have h := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left (H.row j) (b.nonneg j)
    rw [← sum_mul,b.prob,one_mul] at h
    unfold joint
    rw [sum_comm]
    simpa only [mul_sum,mul_assoc,mul_left_comm (b.p _) (x.p _)] using h
  have hi : joint a y (G.gap ((1-δ)*z)) ≤ δ*z := by
    have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (H.col i) (a.nonneg i)
    rw [← sum_mul,a.prob,one_mul] at h
    simpa only [joint,mul_sum,mul_assoc,mul_left_comm (y.p _) (a.p _)] using h
  constructor <;> linarith

theorem propagate_lower (hd : 0 < δ) (h1 : δ ≤ 1)
    (r : Row I J) (c : Col I J) (h : Hist I J) {s : ℝ} (hs : 0 ≤ s)
    (low : z ≤ joint (r h) (c h) (G.nextValue δ z))
    (ih : ∀ g, z-s ≤ G.payoff r c δ g) :
    z-(1-δ)*s ≤ G.payoff r c δ h := by
  rw [payoff_rec _ _ _ hd h1]
  have hq := sub_nonneg.mpr h1
  apply (sub_le_sub low (le_refl ((1-δ)*s))).trans
  rw [sub_eq_add_neg,← joint_shift]
  apply joint_mono
  intro i j
  unfold nextValue
  split
  · rw [← sub_eq_add_neg,← mul_sub]
    exact mul_le_mul_of_nonneg_left (ih _) hq
  · exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg hq hs))

theorem propagate_upper (hd : 0 < δ) (h1 : δ ≤ 1)
    (r : Row I J) (c : Col I J) (h : Hist I J) {s : ℝ} (hs : 0 ≤ s)
    (high : joint (r h) (c h) (G.nextValue δ z) ≤ z)
    (ih : ∀ g, G.payoff r c δ g ≤ z+s) :
    G.payoff r c δ h ≤ z+(1-δ)*s := by
  rw [payoff_rec _ _ _ hd h1]
  have hq := sub_nonneg.mpr h1
  apply le_trans _ (add_le_add_left high ((1-δ)*s))
  rw [← joint_shift]
  apply joint_mono
  intro i j
  unfold nextValue
  split
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ih _) hq
  · exact le_add_of_nonneg_right (mul_nonneg hq hs)

theorem DiscountSaddle.estimates (H : G.DiscountSaddle δ z x y) (hd : 0 < δ) (h1 : δ ≤ 1)
    (r : Row I J) (c : Col I J) (n : ℕ) (h : Hist I J) :
    z - (1-δ)^n * (|z|+G.rewardBound) ≤ G.payoff (fun _ => x) c δ h ∧
    G.payoff r (fun _ => y) δ h ≤ z + (1-δ)^n * (|z|+G.rewardBound) := by
  induction n generalizing h with
  | zero =>
    have lo := (abs_le.mp (G.paid_bound (fun _ => x) c hd h1 h).2).1
    have hi := (abs_le.mp (G.paid_bound r (fun _ => y) hd h1 h).2).2
    rw [pow_zero,one_mul]
    constructor <;> linarith [le_abs_self z,neg_le_abs z]
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    have pos := mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) n)
      (add_nonneg (abs_nonneg z) G.bound_nonneg)
    have pair := H.steps (r h) (c h)
    exact ⟨propagate_lower hd h1 (fun _ => x) c h pos pair.1 (fun g => (ih g).1),
      propagate_upper hd h1 r (fun _ => y) h pos pair.2 (fun g => (ih g).2)⟩

/-- Exact security at a fixed discount against arbitrary behavioral responses,
conditional on starting live at any history. -/
theorem DiscountSaddle.security (H : G.DiscountSaddle δ z x y) (hd : 0 < δ) (h1 : δ ≤ 1)
    (r : Row I J) (c : Col I J) (h : Hist I J) :
    z ≤ ∑' k, G.paid (fun _ => x) c δ h k ∧
    (∑' k, G.paid r (fun _ => y) δ h k) ≤ z := by
  let e (n : ℕ) := (1-δ)^n * (|z|+G.rewardBound)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h1)
        (show 1-δ < 1 by linarith)).mul_const (|z|+G.rewardBound)
  have a : Tendsto (fun n => z - e n) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x:=z)).sub he
  have b : Tendsto (fun n => z + e n) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x:=z)).add he
  exact ⟨le_of_tendsto a (Eventually.of_forall fun n => (H.estimates hd h1 r c n h).1),
    ge_of_tendsto b (Eventually.of_forall fun n => (H.estimates hd h1 r c n h).2)⟩

theorem DiscountSaddle.value (H : G.DiscountSaddle δ z x y) (hd : 0 < δ) (h1 : δ ≤ 1)
    (h : Hist I J) : HasSum (G.paid (fun _ => x) (fun _ => y) δ h) z := by
  have hv := H.security hd h1 (fun _ => x) (fun _ => y) h
  rw [hv.1.antisymm hv.2]
  exact (G.paid_bound (fun _ => x) (fun _ => y) hd h1 h).1.hasSum

end Graviterra.Absorption.Game

module
public import TetraStereo.SynthesisProduct

@[expose] public section
/-! Graviterra · First absorption and zero payoff on perpetual play. -/
noncomputable section
namespace Graviterra.Absorption.Game
open Finset Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] (G : Game I J) (r : Row I J) (c : Col I J)


/-- Expected contribution of f at the first absorbing pair when it occurs
at round k+1. Continuing at that round makes a zero contribution. -/
def first (f : I → J → ℝ) : ℕ → Hist I J → ℝ
  | 0,h => joint (r h) (c h) fun i j => if G.loop i j then 0 else f i j
  | k+1,h => joint (r h) (c h) fun i j =>
    if G.loop i j then first f k ((i,j)::h) else 0

def hit (h : Hist I J) (k : ℕ) := G.first r c (fun _ _ => 1) k h
def rewardAt (h : Hist I J) (k : ℕ) :=
  G.first r c (fun i j => G.reward i j) k h

theorem hit_eq (h : Hist I J) (k : ℕ) :
    G.hit r c h k = G.survival r c k h - G.survival r c (k+1) h := by
  induction k generalizing h with
  | zero =>
    rw [hit,first,survival,survival]
    conv_rhs => lhs;rw [← joint_const (r h) (c h) 1]
    simp only [joint,←sum_sub_distrib,survival]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp
  | succ k ih =>
    rw [hit,first,survival,survival]
    simp only [joint,←sum_sub_distrib,←mul_sub]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · rw [←ih];rfl
    · simp

theorem rewardAt_eq (h : Hist I J) (k : ℕ) :
    G.rewardAt r c h k = G.stage r c (k+1) h - G.stage r c k h := by
  induction k generalizing h with
  | zero => simp [rewardAt,first,stage]
  | succ k ih =>
    rw [rewardAt,first,stage,stage]
    simp only [joint,←sum_sub_distrib,←mul_sub]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · rw [←ih];rfl
    · simp

theorem hit_sum (h : Hist I J) (n : ℕ) :
    (∑ k ∈ range n, G.hit r c h k) = 1 - G.survival r c n h := by
  induction n with
  | zero => simp [survival]
  | succ n ih => rw [sum_range_succ,ih,hit_eq];ring

theorem hit_nonneg (h : Hist I J) (k : ℕ) : 0 ≤ G.hit r c h k := by
  induction k generalizing h with
  | zero =>
    rw [hit,first]
    conv_lhs => rw [← joint_const (r h) (c h) 0]
    apply joint_mono
    intro i j
    split <;> simp
  | succ k ih =>
    rw [hit,first]
    conv_lhs => rw [← joint_const (r h) (c h) 0]
    apply joint_mono
    intro i j
    split
    · exact ih _
    · exact le_rfl

theorem survival_nonneg (h : Hist I J) (n : ℕ) : 0 ≤ G.survival r c n h := by
  induction n generalizing h with
  | zero => simp [survival]
  | succ n ih =>
    rw [survival]
    conv_lhs => rw [← joint_const (r h) (c h) 0]
    apply joint_mono
    intro i j
    split
    · exact ih _
    · exact le_rfl

theorem hit_summable (h : Hist I J) : Summable (G.hit r c h) :=
  summable_of_sum_range_le (c:=1) (G.hit_nonneg r c h) fun n => by
    rw [hit_sum]
    exact sub_le_self _ (G.survival_nonneg r c _ _)

end Graviterra.Absorption.Game

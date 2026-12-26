module
public import TetraStereo.GameBalance

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

/-- Lists have the newest action pair first. Choices are independent given a history. -/
structure Mix (I : Type) [Fintype I] where
  p : I → ℝ
  nonneg : ∀ i, 0 ≤ p i
  prob : ∑ i, p i = 1

structure Game (I J : Type) where
  loop : I → J → Prop
  reward : I → J → ℚ

abbrev Hist (I J : Type) := List (I × J)
abbrev Row (I J : Type) [Fintype I] := Hist I J → Mix I
abbrev Col (I J : Type) [Fintype J] := Hist I J → Mix J

namespace Game
variable (G : Game I J)
def gap (α : ℝ) (i : I) (j : J) : ℝ :=
  if G.loop i j then 0 else G.reward i j - α
def waiting (i : I) (j : J) : ℝ := if G.loop i j then 1 else 0

def rowEqual (x : I → ℝ) (α : ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ j, ∃ i, ¬ G.loop i j) ∧ ∀ j, ∑ i, x i * G.gap α i j = 0
def colEqual (y : J → ℝ) (α : ℝ) : Prop :=
  (∀ j, 0 < y j) ∧ (∀ i, ∃ j, ¬ G.loop i j) ∧ ∀ i, ∑ j, y j * G.gap α i j = 0

def Equalizers (α : ℝ) : Prop := ∃ x y, G.rowEqual x α ∧ G.colEqual y α

def joint (x : Mix I) (y : Mix J) (f : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, x.p i * y.p j * f i j

theorem joint_mono (x : Mix I) (y : Mix J) (f g : I → J → ℝ)
    (h : ∀ i j, f i j ≤ g i j) : joint x y f ≤ joint x y g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j)
    (mul_nonneg (x.nonneg i) (y.nonneg j))

theorem joint_const (x : Mix I) (y : Mix J) (z : ℝ) :
    joint x y (fun _ _ => z) = z := by
  simp only [joint, ← sum_mul, ← mul_sum, x.prob, y.prob, mul_one, one_mul]

/-- Survival probability after n rounds, conditional on being live at h. -/
def survival (r : Row I J) (c : Col I J) : ℕ → Hist I J → ℝ
  | 0, _ => 1
  | n+1, h => joint (r h) (c h) fun i j =>
      if G.loop i j then survival r c n ((i,j)::h) else 0

/-- Expected reward on stage n (stages numbered from one). -/
def stage (r : Row I J) (c : Col I J) : ℕ → Hist I J → ℝ
  | 0, _ => 0
  | n+1, h => joint (r h) (c h) fun i j =>
      if G.loop i j then stage r c n ((i,j)::h) else G.reward i j

structure Control (r : Row I J) (c : Col I J) (α q : ℝ) : Prop where
  nonneg : 0 ≤ q
  lt : q < 1
  center : ∀ h, joint (r h) (c h) (G.gap α) = 0
  bound : ∀ h, joint (r h) (c h) G.waiting ≤ q

variable {G} {r : Row I J} {c : Col I J} {α q : ℝ}

theorem Control.tail (H : G.Control r c α q) (n : ℕ) (h : Hist I J) :
    0 ≤ G.survival r c n h ∧ G.survival r c n h ≤ q^n := by
  induction n generalizing h with
  | zero => simp [survival]
  | succ n ih =>
    rw [survival]
    constructor
    · conv_lhs => rw [← joint_const (r h) (c h) 0]
      apply joint_mono
      intro i j
      split
      · exact (ih _).1
      · exact le_rfl
    · rw [pow_succ]
      apply le_trans _ (mul_le_mul_of_nonneg_left (H.bound h) (pow_nonneg H.nonneg n))
      unfold joint
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((r h).nonneg i) ((c h).nonneg j))
      simp only [waiting]
      split
      · simpa using (ih ((i,j)::h)).2
      · simp

theorem Control.stage_exact (H : G.Control r c α q) (n : ℕ) (h : Hist I J) :
    G.stage r c n h = α * (1 - G.survival r c n h) := by
  induction n generalizing h with
  | zero => simp [stage,survival]
  | succ n ih =>
    rw [stage,survival,mul_sub,mul_one]
    conv_rhs =>
      lhs
      rw [← joint_const (r h) (c h) α, ← add_zero (joint _ _ _), ← H.center h]
    simp only [joint, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold gap
    split
    · rw [ih]; ring
    · ring

theorem Control.limit (H : G.Control r c α q) (h : Hist I J) :
    Tendsto (fun n => G.stage r c n h) atTop (𝓝 α) := by
  have hu : Tendsto (fun n => G.survival r c n h) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one H.nonneg H.lt)
      (fun n => (H.tail n h).1) (fun n => (H.tail n h).2)
  simpa only [H.stage_exact,sub_zero,mul_one] using
    (tendsto_const_nhds (x := α)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hu)

end Game
end Graviterra.Absorption


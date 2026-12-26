module
public import TetraStereo.ConstructionOpen
public import Mathlib.Topology.Order.Compact
/-!
Graviterra • a uniform bound for the scaled errors of the optimal-size mask.
-/
open Matrix Polynomial Filter Topology Set
open scoped ComplexConjugate
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem continuous_node (k : ℕ) :
    Continuous (fun t : Vec n ℂ => (nodePoly t).coeff k) := by
  suffices ∀ s : Finset (Fin (n+1)), ∀ l,
      Continuous (fun t : Vec n ℂ => (∏ i ∈ s, (X - C (t i))).coeff l) from this _ k
  intro s
  induction s using Finset.induction_on with
  | empty => intro l; simp; exact continuous_const
  | @insert i s his ih =>
    intro l
    simp only [Finset.prod_insert his]
    cases l with
    | zero =>
      simp only [sub_mul,coeff_sub,coeff_C_mul,coeff_X_mul_zero]
      exact continuous_const.sub ((continuous_apply i).mul (ih 0))
    | succ l =>
      simp only [coeff_X_sub_C_mul]
      exact (ih l).sub ((continuous_apply i).mul (ih _))

theorem continuous_assigned (i j : Fin (n+1)) :
    Continuous (fun p : ℝ × ℝ × Vec n ℂ => assigned p.1 p.2.1 p.2.2 i j) := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [assigned, Matrix.of_apply,Fin.lastCases_last,closing]
    have ht := (continuous_node (n := n) j.val).comp (continuous_snd.comp continuous_snd :
      Continuous (fun p : ℝ × ℝ × Vec n ℂ => p.2.2))
    split <;> exact Continuous.sub (by fun_prop) (Continuous.mul (by fun_prop)
      (Complex.continuous_re.comp ht))
  · simp only [assigned, Matrix.of_apply,Fin.lastCases_castSucc]
    split_ifs <;> fun_prop

def weight (n : ℕ) (e : ℝ) := (1-beta n e)*(1+n*e*(1-e))/(2-e)

theorem weight_eq {e η : ℝ} (h : Small n e η) (r : ℝ) :
    weight n e * r = e * ((1-beta n e)*r/beta n e) := by
  obtain ⟨he,h₁,_,_⟩ := h
  have h₂ : 0 < 2-e := by linarith
  unfold weight
  generalize hb : 1 - beta n e = b
  unfold beta
  generalize hs : 1 + (n:ℝ)*e*(1-e) = s
  have hp : 0 < s := by rw [←hs];positivity
  generalize ht : 2-e = t at h₂ ⊢
  field_simp

def scaled {n : ℕ} (d : Vec n ℂ) (r₀ : ℝ) (p : ℝ × ℝ) : Mat (n+1) ℝ :=
  let e := p.1
  let r := r₀ * p.2
  mask (n+1) ℝ * (leftLift (n+1) e *
    (assigned (e*r) (weight (n+1) e*r) (nodes d (beta (n+1) e) p.2) * rightLift (n+1) e))

theorem assigned_scale (r c e : ℝ) (t : Vec n ℂ) :
    assigned (e*r) (e*c) t = e • assigned r c t := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [assigned,closing]
    split <;> ring
  · simp [assigned]
    split_ifs <;> ring

theorem scaled_eq (α : ℝ) (d : Vec n ℂ) (r₀ u : ℝ) {e η : ℝ}
    (h : Small (n+1) e η) :
    scaled d r₀ (e,u) = e • (mask (n+1) ℝ *
      realTable α e (assigned (r₀*u) ((1-beta (n+1) e)*(r₀*u)/beta (n+1) e)
        (nodes d (beta (n+1) e) u)) - α • mask (n+1) ℝ) := by
  simp only [scaled, weight_eq h, assigned_scale, realTable,Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_add, Matrix.mul_one,add_sub_cancel_left]


def cutoff (n : ℕ) := 1/((n:ℝ)+1)
theorem cutoff_pos (n : ℕ) : 0 < cutoff n := by unfold cutoff;positivity

theorem cutoff_small {e : ℝ} (hn : n ≠ 0) (he : e ≤ cutoff n) (hp : 0 < e) :
    Small n e (2*e) := by
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp he
  have h₀ : (0:ℝ) ≤ n*e := by positivity
  refine ⟨hp,?_,by linarith,by linarith⟩
  have : (0:ℝ) < n*e := by positivity
  linarith

theorem scaled_cont (d : Vec n ℂ) (r₀ : ℝ) (i j : Fin (n+1+1)) {e u : ℝ}
    (he : e ∈ Icc 0 (cutoff (n+1))) (hu : u ∈ Icc (1/2:ℝ) (3/2)) :
    ContinuousAt (fun p => scaled d r₀ p i j) (e,u) := by
  have h₁ : 1 - (↑(n+1):ℝ)*e ≠ 0 := by
    rcases he.1.eq_or_lt with h|h
    · simp [← h]
    exact (sub_pos.mpr (cutoff_small (Nat.succ_ne_zero _) he.2 h).2.2.1).ne'
  have h₂ : 2 - e ≠ 0 := by
    rcases he.1.eq_or_lt with h|h
    · norm_num [← h]
    have := (cutoff_small (Nat.succ_ne_zero _) he.2 h).2.1
    linarith
  have h₃ : 1 - beta (n+1) e ≠ 0 := by
    rcases he.1.eq_or_lt with h|h
    · simp [← h,beta]
    have ⟨hb,hb₁⟩ := beta_small (cutoff_small (Nat.succ_ne_zero _) he.2 h)
    exact (sub_pos.mpr ((le_mul_of_one_le_left hb.le (by norm_cast;omega :
      (1:ℝ) ≤ ↑(n+1))).trans_lt hb₁)).ne'
  have h₄ : (u:ℂ) ≠ 0 := by
    exact_mod_cast (show (0:ℝ) < u from lt_of_lt_of_le (by norm_num) hu.1).ne'
  have h₅ : 1 + (↑(n+1):ℝ)*e*(1-e) ≠ 0 := by
    rcases he.1.eq_or_lt with h|h
    · simp [← h]
    have := (cutoff_small (Nat.succ_ne_zero _) he.2 h).2.1
    positivity
  have hb : ContinuousAt (fun p : ℝ × ℝ => beta (n+1) p.1) (e,u) := by
    unfold beta
    fun_prop (disch := exact h₅)
  have hw : ContinuousAt (fun p : ℝ × ℝ => weight (n+1) p.1) (e,u) := by
    unfold weight
    fun_prop (disch := exact h₂)
  have hnodes : ContinuousAt
      (fun p : ℝ × ℝ => nodes d (beta (n+1) p.1) p.2) (e,u) := by
    unfold nodes
    fun_prop (disch := first | exact h₃ | exact h₄)
  have hz (k l : Fin (n+1)) : ContinuousAt (fun p : ℝ × ℝ =>
      assigned (p.1*(r₀*p.2)) (weight (n+1) p.1*(r₀*p.2))
        (nodes d (beta (n+1) p.1) p.2) k l) (e,u) := by
    refine (continuous_assigned k l).continuousAt.comp (f := fun p : ℝ × ℝ =>
      (p.1*(r₀*p.2), weight (n+1) p.1*(r₀*p.2), nodes d (beta (n+1) p.1) p.2)) ?_
    exact ContinuousAt.prodMk (by fun_prop) (ContinuousAt.prodMk (by fun_prop) hnodes)
  have hl (k : Fin (n+1+1)) (l : Fin (n+1)) :
      ContinuousAt (fun p : ℝ × ℝ => leftLift (n+1) p.1 k l) (e,u) := by
    refine Fin.cases ?_ (fun a => ?_) k <;>
      simp only [leftLift, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero] <;>
      fun_prop (disch := exact h₁)
  have hr (k : Fin (n+1)) (l : Fin (n+1+1)) :
      ContinuousAt (fun p : ℝ × ℝ => rightLift (n+1) p.1 k l) (e,u) := by
    refine Fin.cases ?_ (fun a => ?_) l <;>
      simp only [rightLift, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero] <;> fun_prop
  simp only [scaled, Matrix.mul_apply]
  fun_prop


theorem scaled_bound (d : Vec n ℂ) (r₀ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (e u : ℝ), e ∈ Icc 0 (cutoff (n+1)) →
      u ∈ Icc (1/2:ℝ) (3/2) → ∀ i j, |scaled d r₀ (e,u) i j| < A := by
  let K := Icc 0 (cutoff (n+1)) ×ˢ Icc (1/2:ℝ) (3/2)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h (i j : Fin (n+1+1)) : ∃ A : ℝ, ∀ p ∈ K, |scaled d r₀ p i j| ≤ A := by
    have hc : ContinuousOn (fun p => |scaled d r₀ p i j|) K := by
      rintro ⟨e,u⟩ h
      exact (scaled_cont d r₀ i j h.1 h.2).abs.continuousWithinAt
    obtain ⟨a,ha⟩ := hk.bddAbove_image hc
    exact ⟨a,fun p hp => ha ⟨p,hp,rfl⟩⟩
  choose a ha using h
  obtain ⟨b,hb⟩ := (Set.finite_range (fun p : Fin (n+1+1) × Fin (n+1+1) =>
    a p.1 p.2)).bddAbove
  refine ⟨max 0 b + 1,by positivity,fun e u he hu i j => ?_⟩
  have hab : a i j ≤ b := hb ⟨(i,j),rfl⟩
  exact (ha i j _ ⟨he,hu⟩).trans_lt
    ((hab.trans (le_max_right 0 b)).trans_lt (by linarith))

theorem residual_near (d : Fin n → ℂ) (hn : 2 ≤ n) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ u ∈ Icc (1/2:ℝ) (3/2),
      residual d (beta n e) u = 0 ∧ ∀ i, ‖nodes d (beta n e) u i‖ < 1 := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : ∀ᶠ e in 𝓝 (0:ℝ), residual d (beta n e) (1/2) < 0 :=
    (residual_small d (1/2)).eventually_lt continuousAt_const (by
      simp [residual,nodes,beta]
      linarith)
  have h₂ : ∀ᶠ e in 𝓝 (0:ℝ), 0 < residual d (beta n e) (3/2) :=
    continuousAt_const.eventually_lt (residual_small d (3/2)) (by
      simp [residual,nodes,beta]
      linarith)
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
      (nodes_small d).filter_mono nhdsWithin_le_nhds] with e hlo hhi h4
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc (by norm_num)
    (residual_cont d (beta n e)) (show (0:ℝ) ∈ Icc _ _ from ⟨hlo.le,hhi.le⟩)
  exact ⟨u,hu,heq,h4 u hu⟩


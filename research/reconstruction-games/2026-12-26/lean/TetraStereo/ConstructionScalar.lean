module
public import TetraStereo.ConstructionReal
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.LinearCombination

/-! Graviterra • the balancing scalar via a uniform intermediate-value argument. -/
open Matrix Filter Topology Set
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

def nodes (d : Fin n → ℂ) (b u : ℝ) : Fin n → ℂ :=
  fun i => (b/(1-b):ℝ) * (d i/(u : ℂ)-1)

def residual (d : Fin n → ℂ) (b u : ℝ) : ℝ :=
  n*u - ((n:ℝ)-1) - (1-b)*u * (∏ i, (1-nodes d b u i)).re

theorem residual_small (d : Fin n → ℂ) (u : ℝ) :
    ContinuousAt (fun e => residual d (beta n e) u) 0 := by
  unfold residual nodes beta
  fun_prop (disch := norm_num)

theorem residual_cont (d : Fin n → ℂ) (b : ℝ) :
    ContinuousOn (residual d b) (Icc (1/2) (3/2)) := by
  have h (u : ℝ) (hu : u ∈ Icc (1/2:ℝ) (3/2)) : (u : ℂ) ≠ 0 := by
    exact_mod_cast (show (0:ℝ) < u from lt_of_lt_of_le (by norm_num) hu.1).ne'
  unfold residual nodes
  fun_prop (disch := exact h _ (by assumption))

theorem nodes_small (d : Fin n → ℂ) : ∀ᶠ e in 𝓝 (0:ℝ),
    ∀ u ∈ Icc (1/2:ℝ) (3/2), ∀ i, ‖nodes d (beta n e) u i‖ < 1 := by
  have h : ∀ᶠ e in 𝓝 (0:ℝ), ∀ i,
      ‖(beta n e/(1-beta n e) : ℝ)‖ * (2*‖d i‖+1) < 1 := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun e : ℝ =>
        ‖(beta n e/(1-beta n e) : ℝ)‖ * (2*‖d i‖+1)) 0 := by
      unfold beta
      fun_prop (disch := norm_num)
    exact hc.eventually_lt continuousAt_const (by norm_num [beta])
  filter_upwards [h] with e he u hu i
  rw [nodes,norm_mul, Complex.norm_real]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (he i)
  refine (norm_sub_le _ _).trans ?_
  have hyp : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hyp.le]
  exact add_le_add_left ((div_le_iff₀ hyp).mpr (by nlinarith [hu.1,norm_nonneg (d i)])) _

theorem locate_residual (d : Fin n → ℂ) (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ (e u : ℝ), Small n e η ∧ 0 < u ∧ residual d (beta n e) u = 0 ∧
    ∀ i, ‖nodes d (beta n e) u i‖ < 1 := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : ∀ᶠ e in 𝓝 (0:ℝ), residual d (beta n e) (1/2) < 0 :=
    (residual_small d (1/2)).eventually_lt continuousAt_const (by
      simp [residual,nodes,beta]
      linarith)
  have h₂ : ∀ᶠ e in 𝓝 (0:ℝ), 0 < residual d (beta n e) (3/2) :=
    continuousAt_const.eventually_lt (residual_small d (3/2)) (by
      simp [residual,nodes,beta]
      linarith)
  have h₃ : ∀ᶠ e in 𝓝 (0:ℝ), (n:ℝ) * e < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simp)
  have ha : ∀ᶠ e in 𝓝[>] (0:ℝ), Small n e η ∧ residual d (beta n e) (1/2) < 0 ∧
      0 < residual d (beta n e) (3/2) ∧
      ∀ u ∈ Icc (1/2:ℝ) (3/2), ∀ i, ‖nodes d (beta n e) u i‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds hη).filter_mono nhdsWithin_le_nhds,
      h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
      h₃.filter_mono nhdsWithin_le_nhds,(nodes_small d).filter_mono nhdsWithin_le_nhds]
      with e he h1 heη hlo hhi h3 h4
    exact ⟨⟨he,h1,h3,heη⟩,hlo,hhi,h4⟩
  obtain ⟨e,he,hlo,hhi,h4⟩ := ha.exists
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc (by norm_num)
    (residual_cont d (beta n e)) (show (0:ℝ) ∈ Icc _ _ from ⟨hlo.le,hhi.le⟩)
  exact ⟨e,u,he,lt_of_lt_of_le (by norm_num) hu.1,heq,h4 u hu⟩


open scoped ComplexConjugate

theorem assignment_parameters (δ : Fin n → ℂ) (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η)
    (ht : ∑ i, (δ i).re ≠ 0)
    (σ : Equiv.Perm (Fin n)) (hs : ∀ i, conj (δ i) = δ (σ i)) :
    ∃ (e r c : ℝ) (t : Fin n → ℂ), Small n e η ∧
     (∀ i, conj (t i) = t (σ i)) ∧ (∀ i, ‖t i‖ < 1) ∧
     (∀ i, δ i = (r:ℂ) + c*t i) ∧
     r = beta n e * (r+c) ∧
     c * (∑ i, (t i).re) = -(beta n e) * c * (∏ i, (1-t i)).re := by
  let τ := ∑ i, (δ i).re
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  let r₀ := τ / ((n:ℝ)-1)
  have hr₀ : r₀ ≠ 0 := div_ne_zero ht (sub_pos.mpr hn').ne'
  let d : Fin n → ℂ := fun i => δ i / r₀
  obtain ⟨e,u,he,hu,heq,hm⟩ := locate_residual d hn hη
  let r := r₀ * u
  let b := beta n e
  obtain ⟨hb,hnb⟩ := beta_small he
  change 0 < b at hb
  have hb₁ : 0 < 1-b := sub_pos.mpr <|
    (le_mul_of_one_le_left hb.le hn'.le).trans_lt hnb
  let c := (1-b)*r/b
  let t := nodes d b u
  have hδ (i : Fin n) : δ i = (r:ℂ) + c*t i := by
    have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hr' : (r₀:ℂ) ≠ 0 := by exact_mod_cast hr₀
    have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have h1 : 1 - (b:ℂ) ≠ 0 := by exact_mod_cast hb₁.ne'
    simp only [c,t,r,nodes,d, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul]
    generalize hx : 1 - (b:ℂ) = z at h1 ⊢
    field_simp
    ring
  refine ⟨e,r,c,t,he,?_,hm,hδ,?_,?_⟩
  · intro i; simp [t,nodes,d,hs]
  · change r = b*(r+c)
    unfold c
    field_simp
    ring
  · have hτ : τ = n*r + c*(∑ i, (t i).re) := by
      unfold τ
      simp [hδ, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hτ₀ : r₀ * ((n:ℝ)-1) = τ := div_mul_cancel₀ _ (sub_pos.mpr hn').ne'
    have hc : b*c = (1-b)*r := by
      change b * ((1-b)*r/b) = _
      field_simp
    change (n:ℝ)*u - ((n:ℝ)-1) - (1-b)*u*(∏ i, (1-t i)).re = 0 at heq
    change c * (∑ i, (t i).re) = -b*c*(∏ i, (1-t i)).re
    rw [neg_mul,hc]
    unfold r at *
    linear_combination -hτ - hτ₀ - r₀ * heq


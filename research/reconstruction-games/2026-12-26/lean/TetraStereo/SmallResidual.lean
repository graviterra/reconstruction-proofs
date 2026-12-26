module
public import TetraStereo.SmallProduct

@[expose] public section
/-! Graviterra · A quantitative intermediate-value argument. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


theorem locate {d : Fin n → ℂ} (hn : 2 ≤ n) (hd : ∀ i, ‖d i‖ ≤ B.w k) :
    ∃ e u : ℝ, Regular B (k+1) e ∧ e = (B.w (k+1))⁻¹ ∧ 0 < u ∧ u ≤ 2 ∧ residual d (beta n e) u = 0 ∧
    ∀ i, ‖nodes d (beta n e) u i‖ ≤ 1/8 := by
  let e := (B.w (k+1))⁻¹
  let b := beta n e
  let r := 4*e*(2*B.w k+1)
  have hr : 0 ≤ r := by have := B.pos k;have := B.pos (k+1); unfold r e;positivity
  have hreg : Regular B (k+1) e := reduced B k
  have h0 : 0 < b := (beta_small hreg.small).1
  have h16 : 16 ≤ B.w (k+1) :=
    le_trans (by norm_num : (16:ℝ) ≤ 2^4)
      ((pow_le_pow_left₀ (by norm_num) (B.lo k) 4).trans (B.power k (by omega)))
  have h8 : b ≤ 1/8 := by
    have hl : e ≤ 1/16 := by unfold e;rw [←one_div];gcongr
    exact hreg.beta_bounds.2.trans (by linarith)
  have h1 : r ≤ 1/8 := (le_mul_of_one_le_left hr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n := n))).trans (tiny B k)
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnodes (u : ℝ) (hu : 1/2 ≤ u) (i) : ‖nodes d b u i‖ ≤ r :=
    nodes_bound hd hreg.small.1.le h0.le hreg.beta_bounds.2 (by linarith) hu i
  have hprod (u : ℝ) (hu : 1/2 ≤ u) :
      7/8 ≤ (∏ i, (1-nodes d b u i)).re ∧ (∏ i, (1-nodes d b u i)).re ≤ 9/8 := by
    have ht := prod_variation _ (show r ≤ 1 by linarith) (hnodes u hu) univ
    simp only [card_univ,Fintype.card_fin] at ht
    have ht' : ‖(∏ i, (1-nodes d b u i))-1‖ ≤ 1/8 := ht.trans
      ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hr).trans (tiny B k))
    have hx := (Complex.abs_re_le_norm _).trans ht'
    rw [Complex.sub_re,Complex.one_re,abs_le] at hx
    constructor <;> linarith
  have hlo : residual d b (1/2) ≤ 0 := by
    unfold Construction.residual
    nlinarith [(hprod (1/2) le_rfl).1]
  have hhi : 0 ≤ residual d b (3/2) := by
    unfold Construction.residual
    nlinarith [(hprod (3/2) (by norm_num)).1,(hprod (3/2) (by norm_num)).2]
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc (by norm_num)
    (residual_cont d b) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hlo,hhi⟩)
  exact ⟨e,u,hreg,rfl,by linarith [hu.1],by linarith [hu.2],heq,
    fun i => (hnodes _ hu.1 i).trans h1⟩

end Graviterra.Absorption.Small

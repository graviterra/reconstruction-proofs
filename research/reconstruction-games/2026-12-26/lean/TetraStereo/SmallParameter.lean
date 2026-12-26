module
public import TetraStereo.SmallResidual

@[expose] public section
/-! Graviterra · Bounded assignment of the shifted spectrum. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}

open scoped ComplexConjugate

theorem parameters (δ : Fin n → ℂ) (hn : 2 ≤ n) (hd : ∀ i, ‖δ i‖ ≤ B.w k)
    (hl : 1 ≤ B.w k*|∑ i, (δ i).re|)
    (σ : Equiv.Perm (Fin n)) (hs : ∀ i, conj (δ i) = δ (σ i)) :
    ∃ (e r c : ℝ) (t : Fin n → ℂ), Regular B (k+3) e ∧ e = (B.w (k+3))⁻¹ ∧
     |r| ≤ B.w (k+5) ∧ |c| ≤ B.w (k+5) ∧
     (∀ i, conj (t i) = t (σ i)) ∧ (∀ i, ‖t i‖ ≤ 1/8) ∧
     (∀ i, δ i = (r:ℂ) + c*t i) ∧
     r = beta n e * (r+c) ∧
     c * (∑ i, (t i).re) = -(beta n e) * c * (∏ i, (1-t i)).re := by
  let τ := ∑ i, (δ i).re
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  let r₀ := τ / ((n:ℝ)-1)
  have ht : τ ≠ 0 := by intro e;change 1 ≤ B.w k*|τ| at hl;norm_num [e] at hl
  have hr₀ : r₀ ≠ 0 := div_ne_zero ht (sub_pos.mpr hn').ne'
  let d : Fin n → ℂ := fun i => δ i / r₀
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn3 : (n:ℝ) ≤ B.w k := by have hh := B.dim k;push_cast at hh;linarith
  have hrb : |r₀| ≤ B.w (k+1) := by
    rw [show r₀ = _ from rfl,abs_div,abs_of_pos (sub_pos.mpr hn')]
    apply le_trans (div_le_self (abs_nonneg _) (by linarith))
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_sum (fun i _ => (Complex.abs_re_le_norm _).trans (hd i)))
    simpa using B.mul hn3 le_rfl (B.pos _).le
  have hrl : 1 ≤ B.w (k+1)*|r₀| := by
    have ht' : (n:ℝ)-1 ≤ B.w k := by linarith
    have heq : |τ| = ((n:ℝ)-1)*|r₀| := by
      rw [show r₀ = _ from rfl,abs_div,abs_of_pos (sub_pos.mpr hn'),
        mul_div_cancel₀ _ (sub_pos.mpr hn').ne']
    apply le_trans hl
    change B.w k*|τ| ≤ _
    rw [heq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (B.mul le_rfl ht' (by linarith)) (abs_nonneg _)
  have hd' (i) : ‖d i‖ ≤ B.w (k+2) := by
    rw [show d = _ from rfl,norm_div, Complex.norm_real,Real.norm_eq_abs,
      div_le_iff₀ (abs_pos.mpr hr₀)]
    apply le_trans (le_mul_of_one_le_right (norm_nonneg _) hrl)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (B.mul ((hd i).trans (B.mono (by omega))) le_rfl (B.pos _).le) (abs_nonneg _)
  obtain ⟨e,u,he,hee,hu,hu2,heq,hm⟩ := locate hn hd'
  let r := r₀ * u
  let b := beta n e
  obtain ⟨hb,hnb⟩ := beta_small he.small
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
  have hri : |r| ≤ B.w (k+2) := by
    rw [show r = _ from rfl,abs_mul,abs_of_pos hu]
    exact B.mul hrb (hu2.trans (B.lo _)) hu.le
  have hci : |c| ≤ B.w (k+5) := by
    unfold c
    rw [abs_div,abs_mul,abs_of_pos hb,abs_of_pos hb₁,div_le_iff₀ hb]
    have hb2 : 1 ≤ B.w (k+4)*b := by
      have hbe : e/2 ≤ b := he.beta_bounds.1
      have he' := he.low
      have hp := B.pos (k+3)
      nlinarith [B.twice (k+3)]
    apply le_trans (le_mul_of_one_le_right (mul_nonneg hb₁.le (abs_nonneg _)) hb2)
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hb.le
    exact B.mul ((mul_le_of_le_one_left (abs_nonneg _) (by linarith : 1-b ≤ 1)).trans
      (hri.trans (B.mono (by omega)))) le_rfl (B.pos _).le
  refine ⟨e,r,c,t,he,hee,hri.trans (B.mono (by omega)),hci,?_,hm,hδ,?_,?_⟩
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


end Graviterra.Absorption.Small

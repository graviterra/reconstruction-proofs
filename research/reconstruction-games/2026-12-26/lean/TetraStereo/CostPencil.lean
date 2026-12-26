module
public import TetraStereo.CostPrimal
public import TetraStereo.PencilFinal
public import Mathlib.RingTheory.Algebraic.Integral

/-! # Graviterra · Rational block tables with a prescribed simple coefficient

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped IntermediateField Classical

namespace Graviterra.Cost
open Graviterra.Absorption

def Plan (r : ℝ) (h : ℕ) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P N : Matrix I I ℚ),
    (∀ i j, (0 < P i j ∧ 0 < N i j ∧ P i j + N i j < 1) ∨ (P i j = 0 ∧ N i j = 0)) ∧
    (∃ i, ∀ j, 0 < P i j) ∧
    Dual (fun δ => liftQ P - (r-δ) • liftQ N) h c ∧
    Primal (fun δ => liftQ P - (r-δ) • liftQ N) h c

variable {r c μ : ℝ}

theorem field_eq (hr : 0 < r) : ℚ⟮r⟯ = ℚ⟮r/(1+r)⟯ := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
  · have h := IntermediateField.mem_adjoin_simple_self ℚ (r/(1+r))
    have t := div_mem h (sub_mem (one_mem _) h)
    rw [show r / (1+r) / (1 - r / (1+r)) = r by
      rw [show 1 - r/(1+r) = 1/(1+r) by field_simp;ring];field_simp] at t
    exact t
  · have h := IntermediateField.mem_adjoin_simple_self ℚ r
    exact div_mem h (add_mem (one_mem _) h)

theorem ratio_algebraic (alg : IsAlgebraic ℚ r) :
    IsAlgebraic ℚ (r / (1+r)) := by
  rw [div_eq_mul_inv]
  have int := isAlgebraic_iff_isIntegral.mp alg
  have ha := isAlgebraic_iff_isIntegral.mpr (IsIntegral.add isIntegral_one int)
  exact isAlgebraic_iff_isIntegral.mpr (int.mul (isAlgebraic_iff_isIntegral.mp ha.inv))

theorem pencil_law {n : ℕ} {D Q : Matrix (Fin n) (Fin n) ℚ} {x y : Fin n → ℝ}
    (hr : 0 < r) (h : Pencil.Coarse (r/(1+r)) 1 μ D Q x y) :
    Law (liftQ D - r • liftQ (Q-D)) (liftQ (Q-D)) x y (μ/(1+r)) := by
  have nz : (1+r) ≠ 0 := by positivity
  let θ := r / (1+r)
  have main : liftQ D - r • liftQ (Q-D) = (1+r) • (liftQ D - θ • liftQ Q) := by
    ext i j
    simp [θ]
    field_simp
    ring
  rw [main]
  refine ⟨h.xpos,h.ypos,h.xsum,h.ysum,?_,?_,?_,?_,?_⟩
  · rw [vecMul_smul,vecMul_sub,vecMul_smul,h.left,sub_self,smul_zero]
  · rw [smul_mulVec,sub_mulVec,smul_mulVec,h.right,sub_self,smul_zero]
  · intro z hz
    rw [vecMul_smul,vecMul_sub,vecMul_smul,smul_eq_zero] at hz
    exact h.left_unique _ (sub_eq_zero.mp (hz.resolve_left nz))
  · intro z hz
    rw [smul_mulVec,sub_mulVec,smul_mulVec,smul_eq_zero] at hz
    exact h.right_unique _ (sub_eq_zero.mp (hz.resolve_left nz))
  · rw [map_sub,sub_mulVec,h.right,dotProduct_sub,dotProduct_smul,smul_eq_mul,h.normalized]
    field_simp
    ring

theorem simple_plan (hr : 0 < r) (alg : IsAlgebraic ℚ r)
    (hc : 1+r < c) (hc' : c ∈ ℚ⟮r⟯) : Plan r 1 c := by
  let θ := r/(1+r)
  let μ := (1+r)/c
  have cp : 0 < c := by linarith
  have hμ : 0 < μ := by unfold μ;positivity
  have hm : μ ∈ ℚ⟮θ⟯ := by
    unfold θ
    rw [← field_eq hr]
    exact div_mem (add_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self ℚ r)) hc'
  have ha := ratio_algebraic alg
  obtain ⟨n,hn,D,Q,x,y,H⟩ := Pencil.coarse θ 1 μ ha (by unfold θ;positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) one_pos hm hμ ((div_lt_one cp).mpr hc)
  refine ⟨Fin n,inferInstance,D,Q-D,fun i j => Or.inl ?_,⟨⟨0,hn⟩,fun j =>
    (H.entries _ j).1⟩,?_⟩
  · obtain ⟨a,b,e⟩ := H.entries i j
    rw [Matrix.sub_apply]
    exact ⟨a,by linarith,by linarith⟩
  · have hy : Dense y := by
      apply dense_line ha H.yind H.ysum
      intro i
      change y i ∈ ℚ⟮θ⟯.toSubalgebra.toSubmodule
      rw [← H.yspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    have h := pencil_law hr H
    have hs : 0 < μ/(1+r) := by positivity
    have e : (μ/(1+r))⁻¹ = c := by unfold μ;field_simp
    have repr : (fun δ => liftQ D - (r-δ) • liftQ (Q-D)) =
        fun δ => liftQ D - r • liftQ (Q-D) + δ • liftQ (Q-D) := by
      funext δ
      rw [sub_smul,sub_sub_eq_add_sub,add_sub_right_comm]
    erw [repr,←e]
    exact ⟨h.dual hs,h.primal hs hy⟩

end Graviterra.Cost

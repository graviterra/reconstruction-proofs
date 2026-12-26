module
public import TetraStereo.AsymptoticPropagation
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

def SharpPlan (r : ℝ) (h : ℕ) (c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P N : Matrix I I ℚ),
    (∀ i j, (0 < P i j ∧ 0 < N i j ∧ P i j + N i j < 1) ∨ (P i j = 0 ∧ N i j = 0)) ∧
    (∃ i, ∀ j, 0 < P i j) ∧
    Dual (fun δ => liftQ P - (r-δ) • liftQ N) h c ∧
    Primal (fun δ => liftQ P - (r-δ) • liftQ N) h c ∧
    Spike (fun δ => liftQ P - (r-δ) • liftQ N) h c (minpoly ℚ r).natDegree ∧
    (h = 1 → ∃ K : ℝ, 0 < K ∧ LowerSlope (fun δ => liftQ P - (r-δ) • liftQ N) c K)

theorem simple_sharp (hr : 0 < r) (alg : IsAlgebraic ℚ r)
    (hc : 1+r < c) (hc' : c ∈ ℚ⟮r⟯) : SharpPlan r 1 c := by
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
    have card : Fintype.card (Fin n) = (minpoly ℚ r).natDegree := by
      rw [Fintype.card_fin,← H.degree]
      rw [← IntermediateField.adjoin.finrank ha.isIntegral,
        ← IntermediateField.adjoin.finrank alg.isIntegral,field_eq hr]
    let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    refine ⟨h.dual hs,h.primal hs hy,?_,fun _ => h.slope hs⟩
    rw [← card]
    exact h.spike hs H.yind H.yspan



end Graviterra.Cost

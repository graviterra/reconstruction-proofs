module
public import TetraStereo.PencilSpec
public import TetraStereo.GameNecessity
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField
namespace Graviterra.Absorption.Pencil

variable {I : Type} [Fintype I] [DecidableEq I]
variable {α : ℝ} {T : Matrix I I ℚ} {u : I → ℝ}

/-- The rational span is already the full target field if it contains one. -/
theorem span_eq (ha : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (he : liftQ T *ᵥ u = α • u) (h1 : (1:ℝ) ∈ Submodule.span ℚ (Set.range u)) :
    Submodule.span ℚ (Set.range u) = ℚ⟮α⟯.toSubalgebra.toSubmodule ∧
    LinearIndependent ℚ u := by
  let U := Submodule.span ℚ (Set.range u)
  let := Module.Finite.span_of_finite ℚ (Set.finite_range u)
  have hm (i : I) : α * u i ∈ U := by
    change (α • u) i ∈ U
    rw [← he]
    refine U.sum_mem fun j _ => ?_
    simpa [Algebra.smul_def] using U.smul_mem (T i j) (Submodule.subset_span (Set.mem_range_self j))
  have stab (x) (hx : x ∈ U) : α*x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem y h => obtain ⟨i,rfl⟩ := h; exact hm i
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add];exact U.add_mem ha hb
    | smul t a _ ha => rw [mul_smul_comm];exact U.smul_mem t ha
  have le : ℚ⟮α⟯.toSubalgebra.toSubmodule ≤ U := by
    intro x hx
    change x ∈ ℚ⟮α⟯.toSubalgebra at hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p,rfl⟩ := hx
    change Polynomial.aeval α p ∈ U
    rw [Polynomial.aeval_eq_sum_range]
    have pow_mem (n : ℕ) : α^n ∈ U := by
      induction n with
      | zero => rwa [pow_zero]
      | succ n ih => rw [pow_succ'];exact stab _ ih
    exact U.sum_mem (fun i _ => U.smul_mem _ (pow_mem i))
  have hdim : finrank ℚ ℚ⟮α⟯.toSubalgebra.toSubmodule = Fintype.card I :=
    (IntermediateField.adjoin.finrank ha.isIntegral).trans hd
  have eq := Submodule.eq_of_le_of_finrank_le le ((span_count u).trans_eq hdim.symm)
  refine ⟨eq.symm, linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
  exact (hdim.symm.trans (congrArg (fun V : Submodule ℚ ℝ => finrank ℚ V) eq)).le

theorem basis_of_sum (ha : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (he : liftQ T *ᵥ u = α • u) (hs : ∑ i, u i = 1) :
    Submodule.span ℚ (Set.range u) = ℚ⟮α⟯.toSubalgebra.toSubmodule ∧ LinearIndependent ℚ u := by
  apply span_eq ha hd he
  rw [← hs]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span (Set.mem_range_self i)

theorem sum_ne (ha : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (he : liftQ T *ᵥ u = α • u) (hu : u ≠ 0) : (∑ i, u i) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  let z := (u i)⁻¹ • u
  have hz : liftQ T *ᵥ z = α • z := by rw [show z = _ from rfl,mulVec_smul,he,smul_comm]
  have h1 : (1:ℝ) ∈ Submodule.span ℚ (Set.range z) := by
    have e : z i = 1 := inv_mul_cancel₀ hi
    rw [← e]
    exact Submodule.subset_span (Set.mem_range_self i)
  intro h
  have bad := Fintype.linearIndependent_iff.mp (span_eq ha hd hz h1).2 (fun _ => 1)
    (by simp [z,← mul_sum,h]) i
  exact one_ne_zero bad

theorem unique_of_sum (ha : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (he : liftQ T *ᵥ u = α • u) (hs : ∑ i, u i = 1) (z : I → ℝ)
    (hz : liftQ T *ᵥ z = α • z) : ∃ c : ℝ, z = c • u := by
  refine ⟨∑ i, z i,sub_eq_zero.mp ?_⟩
  by_contra h
  exact sum_ne ha hd (T:=T) (by rw [mulVec_sub,mulVec_smul,he,hz,smul_comm _ α,smul_sub])
    h (by simp [sum_sub_distrib,← mul_sum,hs])

theorem lift_transpose (A : Matrix I I ℚ) : liftQ Aᵀ = (liftQ A)ᵀ := rfl

end Graviterra.Absorption.Pencil

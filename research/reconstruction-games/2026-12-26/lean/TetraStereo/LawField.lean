module
public import TetraStereo.LawSchur
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Graviterra · Prescribed laws in aggregate and difference coordinates. -/
@[expose] public noncomputable section
open Finset Module Graviterra.Absorption
open scoped Classical IntermediateField
namespace Graviterra.Laws
variable {I : Type} [Fintype I] {α : ℝ} {Q : I → I → ℚ} {D : Option I → Option I → ℚ}

variable [DecidableEq I]

def coarse (a : I) (i j : I) : ℚ := if i = j ∧ j ≠ a then 0 else 1
omit [Fintype I] in
theorem coarse_trans (a : I) : tr (coarse a) = coarse a := by
  ext i j
  by_cases h : i=j
  · rw [h];rfl
  · simp [tr,coarse,h,Ne.symm h]

theorem lin_coarse (a : I) (u : I → ℝ) (i : I) :
    linQ (coarse a) u i = (∑ j, u j) - if i = a then 0 else u i := by
  have e (j) : (coarse a i j : ℝ) * u j =
      u j - (if j = i then (if i = a then 0 else u i) else 0) := by
    by_cases h : j = i
    · subst j; by_cases he : i = a <;> simp [coarse,he]
    · simp [coarse,h,Ne.symm h]
  simp only [linQ,e,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte]

theorem field_span (a : I) (u : I → ℝ) (hs : ∑ i, u i = 1)
    (halg : IsAlgebraic ℚ α) (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (E : I → I → ℚ) (hu : whole α E (coarse a) u) :
    Submodule.span ℚ (Set.range u) = ℚ⟮α⟯.toSubalgebra.toSubmodule := by
  let U := Submodule.span ℚ (Set.range u)
  let := Module.Finite.span_of_finite ℚ (Set.finite_range u)
  have h1 : (1:ℝ) ∈ U := hs ▸ U.sum_mem (t := (univ : Finset I))
    (fun i _ => Submodule.subset_span (Set.mem_range_self (f := u) i))
  have hh (i : I) : α * linQ (coarse a) u i ∈ U := by
    rw [← hu i]
    refine Submodule.sum_mem _ fun j _ => ?_
    simpa [Algebra.smul_def] using U.smul_mem (E i j) (Submodule.subset_span (Set.mem_range_self j))
  have he (i) : α * u i ∈ U := by
    have e1 := hh a
    simp [lin_coarse,hs] at e1
    by_cases h : i = a
    · subst i
      have hsum : (∑ j, α * linQ (coarse a) u j) ∈ U := U.sum_mem (fun j _ => hh j)
      have hδ (j) : α * linQ (coarse a) u j =
          α - α*u j + (if j = a then α*u j else 0) := by
        by_cases e : j=a <;> simp [lin_coarse,hs,e]; ring
      simp only [hδ,sum_add_distrib,sum_sub_distrib,← mul_sum,hs,mul_one,sum_ite_eq',
        mem_univ,↓reduceIte] at hsum
      exact (U.add_mem_iff_right (U.sub_mem (U.sum_mem (t := (univ : Finset I)) (fun _ _ => e1)) e1)).mp hsum
    · have h' := hh i
      simpa [lin_coarse,hs,h,mul_sub] using U.sub_mem e1 h'
  have stab (x) (hx : x ∈ U) : α*x ∈ U := by
    induction hx using Submodule.span_induction with
    | mem y h => obtain ⟨i,rfl⟩ := h; exact he i
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add];exact U.add_mem ha hb
    | smul t a _ ha => rw [mul_smul_comm];exact U.smul_mem t ha
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    change x ∈ ℚ⟮α⟯.toSubalgebra at hx
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p,rfl⟩ := hx
    change Polynomial.aeval α p ∈ U
    rw [Polynomial.aeval_eq_sum_range]
    have pow_mem (n : ℕ) : α^n ∈ U := by
      induction n with
      | zero => rwa [pow_zero]
      | succ n ih => rw [pow_succ'];exact stab _ ih
    exact U.sum_mem (fun i _ => U.smul_mem _ (pow_mem i))
  · change finrank ℚ U ≤ finrank ℚ ℚ⟮α⟯
    rw [IntermediateField.adjoin.finrank halg.isIntegral,hd]
    exact span_count u

end Graviterra.Laws


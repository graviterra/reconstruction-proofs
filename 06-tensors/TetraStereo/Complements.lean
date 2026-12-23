module
public import TetraStereo.Eigen

/-!
# Graviterra · Uniform sampling over laws and the finite-plane example
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
open MeasureTheory Module
open scoped Classical
namespace Graviterra.TensorDetection
universe ku iu

theorem finite_plane (K : Type ku) [Field K] [Finite K] :
    let L := {B : Submodule K (Fin 2 → K) | finrank K B = 1}
    L.Finite ∧ (∀ x : Fin 2 → K, ∃ B ∈ L, x ∈ B) ∧
      ¬ power (Fin 2) (⊤ : Submodule K (Fin 2 → K)) ≤ record (Fin 2) L := by
  intro L
  have dim : finrank K (⊤ : Submodule K (Fin 2 → K)) = 2 := by
    rw [finrank_top, finrank_pi, Fintype.card_fin]
  have member (x : Fin 2 → K) (hx : x ≠ 0) : ∃ B ∈ L, x ∈ B :=
    ⟨Submodule.span K {x}, finrank_span_singleton hx, Submodule.subset_span (by simp)⟩
  refine ⟨Set.toFinite _, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · obtain ⟨y,hy⟩ := exists_ne (0 : Fin 2 → K)
      obtain ⟨B,hB,_⟩ := member y hy
      exact ⟨B,hB,hx.symm ▸ B.zero_mem⟩
    exact member x hx
  have cert := detCert (K := K) (A := (⊤ : Submodule K (Fin 2 → K)))
    (B := ⊥) (by simp)
  rw [dim] at cert
  apply Cert.excludes
  apply cert.mono
  intro B hB
  left
  apply lt_top_iff_ne_top.mpr
  intro eq
  change finrank K B = 1 at hB
  rw [eq,dim] at hB
  contradiction

namespace Law.Projection
variable {I : Type iu} [Fintype I] {n : ℕ}
attribute [local instance 2000] NormedField.toNormedSpace

theorem outcome_integrable (μ : Measure (Projection I)) [IsProbabilityMeasure μ]
    (v : Fin n → Setting I) (b : Fin n → Bool) : Integrable (fun p => outcome v p b) μ := by
  let g (j : Fin n) := fun p => bitProb (v j) p (b j)
  have mg (j) : Measurable (g j) := by
    by_cases e : b j = true
    · simpa only [g,bitProb,e,ite_true] using response_measurable (v j)
    simp only [g,bitProb,ite_eq_right e]
    exact (measurable_const.sub (response_measurable (v j)) : Measurable (fun p => 1 - response (v j) p))
  have bd (p) (j) : |g j p| ≤ 1 := by
    have bnd := bit_bounds (v j) p (b j)
    exact (abs_of_nonneg bnd.1).trans_le bnd.2
  have it := integrable_products μ mg bd (fun j : Fin n => j)
  convert it using 1
  ext p
  rw [Finset.prod_apply]
  rfl

theorem average_mismatch [Nonempty I] (q : Fin n → Projection I) :
    ∃ v : Fin n → I → Setting I,
      (∀ t i j, (∑ k, (v t j).val k * (v t i).val k) = if i = j then 1 else 0) ∧
      (∀ t i, act (q t) (v t i).val = 0 ∨ act (q t) (v t i).val = (v t i).val) ∧
      ∀ (μ : Measure (Projection I)) [IsProbabilityMeasure μ],
      (∫ p, ∏ t, discrepancy (q t) p ∂μ) =
        (Fintype.card I : ℝ)^n *
          ((∑ a : Fin n → I, ∫ p, outcome (fun t => v t (a t)) p
            (fun t => decide (act (q t) (v t (a t)).val = 0)) ∂μ) /
              (Fintype.card (Fin n → I) : ℝ)) := by
  obtain ⟨v,hv,ev,e⟩ := independent_mismatch q
  refine ⟨v,hv,ev,?_⟩
  intro μ _
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finsetSum _ (fun _ _ =>
    outcome_integrable _ _ _), Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    mul_div_cancel₀ _ (by positivity)]

#print axioms average_mismatch
end Law.Projection
#print axioms finite_plane
end Graviterra.TensorDetection

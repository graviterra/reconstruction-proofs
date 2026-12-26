module
public import TetraStereo.GameDeterministic
public import Mathlib.LinearAlgebra.Charpoly.Basic

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {I J : Type} [Fintype I] [Fintype J]

private theorem invariant_degree {U : Submodule F E} [FiniteDimensional F U]
    (hu : U ≠ ⊥) (α : E) (hm : ∀ x ∈ U, α * x ∈ U) :
    IsAlgebraic F α ∧ (minpoly F α).natDegree ≤ finrank F U := by
  obtain ⟨b,hb,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  let f : Module.End F U := (LinearMap.mulLeft F α).restrict hm
  let z : U := ⟨b,hb⟩
  have step (n : ℕ) : ((f ^ n) z : E) = α^n * b := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change α * ((f ^ n) z : E) = _
      rw [ih,mul_assoc]
  have ev (p : Polynomial F) : ((Polynomial.aeval f p) z : E) =
      Polynomial.aeval α p * b := by
    rw [Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range,Finset.sum_mul]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      step,smul_mul_assoc]
  have he := ev f.charpoly
  rw [LinearMap.aeval_self_charpoly,LinearMap.zero_apply,Submodule.coe_zero] at he
  have hr := (mul_eq_zero.mp he.symm).resolve_right hne
  exact ⟨⟨_,f.charpoly_monic.ne_zero,hr⟩, (Polynomial.natDegree_le_natDegree
    (minpoly.min F α f.charpoly_monic hr)).trans f.charpoly_natDegree.le⟩

private theorem partial_inverse {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module F U] [Module F V] (A : U →ₗ[F] V) :
    ∃ L : V →ₗ[F] U, ∀ x, A (L (A x)) = A x := by
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨S,hS⟩ := A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
  refine ⟨R.comp S, fun x => ?_⟩
  have he : S (A x) = A.rangeRestrict x :=
    DFunLike.congr_fun hS (A.rangeRestrict x)
  rw [LinearMap.comp_apply, he]
  exact congrArg Subtype.val (DFunLike.congr_fun hR (A.rangeRestrict x))

/-- In the absence of a small annihilator, multiplication by α admits a
finite-space differentiation rule. The base-field linear operator need only
differentiate these products, and need not be a derivation of the field. -/
theorem finite_differentiation (α : E) (U : Submodule F E) [FiniteDimensional F U]
    (h : ¬ (IsAlgebraic F α ∧ (minpoly F α).natDegree ≤ finrank F U)) :
    ∃ D : E →ₗ[F] E, ∀ x ∈ U, D (α*x) = α * D x + x := by
  by_cases hu : U = ⊥
  · refine ⟨0,?_⟩
    simp [hu]
  let M := LinearMap.mulLeft F α
  let T := U ⊓ U.comap M
  have lt : T < U := by
    refine lt_of_le_not_ge inf_le_left (fun le => h (invariant_degree hu α ?_))
    exact fun x hx => (le hx).2
  let : FiniteDimensional F T := Submodule.finiteDimensional_of_le lt.le
  have ranklt := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨D,hD⟩ := finite_differentiation α T (fun he => h ⟨he.1,he.2.trans ranklt.le⟩)
  let A : U →ₗ[F] (E ⧸ U) := U.mkQ.comp (M.comp U.subtype)
  obtain ⟨L,hL⟩ := partial_inverse A
  let F : E →ₗ[F] E := M.comp D + LinearMap.id - D.comp M
  let B := U.subtype.comp (L.comp U.mkQ)
  refine ⟨D + F.comp B, fun x hx => ?_⟩
  have bx : B x = 0 := by
    have hz : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
    simp [B,hz]
  have eq : B (α*x) = (L (A ⟨x,hx⟩) : E) := rfl
  have hy : x - B (α*x) ∈ T := by
    refine ⟨U.sub_mem hx (by rw [eq];exact (L (A ⟨x,hx⟩)).property), ?_⟩
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (M (x - B (α*x))) = 0
    rw [eq,map_sub,map_sub]
    exact sub_eq_zero.mpr (hL ⟨x,hx⟩).symm
  have hF : F (x - B (α*x)) = 0 := sub_eq_zero.mpr (hD _ hy).symm
  rw [map_sub] at hF
  rw [LinearMap.add_apply,LinearMap.comp_apply,← sub_eq_zero.mp hF,
    LinearMap.add_apply,LinearMap.comp_apply,bx,map_zero,add_zero]
  change D (α*x) + (α*D x+x-D (α*x)) = _
  ring
termination_by finrank F U

end Graviterra.Absorption


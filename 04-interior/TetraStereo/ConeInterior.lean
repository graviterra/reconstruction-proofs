module
public import TetraStereo.DualInterior
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section
/-! Graviterra · The first win lies inside the contact cone.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
open Set
namespace Graviterra.FirstWin
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
set_option maxHeartbeats 1000000


/-- The contacts span the ambient space whenever the lattice does. -/
theorem span_contacts (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0) :
    Submodule.span ℝ V = ⊤ := by
  by_contra! ne
  obtain ⟨f,hf,zero⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top ne.lt_top inferInstance
  have vanish (v) (hv : v ∈ V) : f v = 0 := by
    rw [← Submodule.mem_bot ℝ,← zero]
    exact ⟨v,Submodule.subset_span hv,rfl⟩
  have pos := dual_positive a many full f hf (fun v hv => (vanish v hv).ge)
  have neg := dual_positive a many full (-f) (neg_ne_zero.mpr hf)
    (fun v hv => by simp [vanish v hv])
  rw [LinearMap.neg_apply] at neg
  linarith

/-- In finite dimension strict positivity on every nonzero member of
the dual cone implies genuine ambient interior. -/
theorem cone_interior (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0) :
    q ∈ interior (PointedCone.hull ℝ V : Set E) := by
  let K := PointedCone.hull ℝ V
  have subset : V ⊆ (K : Set E) := PointedCone.subset_hull
  have large : Submodule.span ℝ (K : Set E) = ⊤ :=
    top_unique ((span_contacts a many full).symm.le.trans (Submodule.span_mono subset))
  have nonempty : (interior (K : Set E)).Nonempty := by
    rw [K.convex.interior_nonempty_iff_affineSpan_eq_top,
      affineSpan_eq_span_of_zero_mem (subset_affineSpan ℝ (K : Set E) K.zero_mem),large]
    rfl
  by_contra out
  obtain ⟨f,hf,bound⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point K.convex out nonempty
  have nonneg : 0 ≤ f q := by simpa using bound 0 K.zero_mem
  have no (v) (hv : v ∈ V) : f v ≤ 0 := by
    by_contra! pos
    have le := bound _ (K.smul_mem (show 0 ≤ (f q+1)/f v by positivity) (subset hv))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne'] at le
    linarith
  have ne : f.toLinearMap ≠ 0 := by
    intro e
    apply hf
    ext x
    exact LinearMap.congr_fun e x
  have neg := dual_positive a many full (-f.toLinearMap) (neg_ne_zero.mpr ne)
    (fun v hv => neg_nonneg.mpr (no v hv))
  exact (neg_nonpos.mpr nonneg).not_gt neg

theorem cone_interior_of_span (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : Submodule.span ℝ (L : Set E) = ⊤) :
    q ∈ interior (PointedCone.hull ℝ V : Set E) := by
  apply cone_interior a many
  intro f vanish
  have hker : Submodule.span ℝ (L : Set E) ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (fun x hx => vanish x hx)
  rw [full,top_le_iff] at hker
  exact LinearMap.ker_eq_top.mp hker

#print axioms cone_interior

end Graviterra.FirstWin

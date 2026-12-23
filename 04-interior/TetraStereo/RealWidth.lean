module
public import TetraStereo.FirstBody
public import TetraStereo.Width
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


open Filter Topology

/- Shrink any point of the closure until the complementary lift
lies in the interior. Compactness then shows the shrunken point is
already in the cone. -/
omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem cone_closed (a : Configuration L V q c h)
    (inside : q ∈ interior (PointedCone.hull ℝ V : Set E)) :
    IsClosed (PointedCone.hull ℝ V : Set E) := by
  let K := PointedCone.hull ℝ V
  apply isClosed_of_closure_subset
  intro x hx
  have ev : ∀ᶠ r : ℝ in 𝓝 0, q - r • x ∈ interior (K : Set E) :=
    ((continuous_const.sub (continuous_id.smul continuous_const) :
      Continuous (fun r : ℝ => q - r • x)).tendsto 0).eventually
        (isOpen_interior.eventually_mem (by simpa using inside))
  obtain ⟨r,hr,e⟩ := ev.exists_gt
  have cl : r • x ∈ closure (K : Set E) := by
    have sub : (fun y => r • y) '' (K : Set E) ⊆ (K : Set E) := by
      rintro _ ⟨v,hv,rfl⟩
      exact PointedCone.smul_mem K hr.le hv
    exact closure_mono sub
      (image_closure_subset_closure_image (continuous_const.smul continuous_id) ⟨x,hx,rfl⟩)
  let U := (fun y => q-y) ⁻¹' interior (K : Set E)
  have op : IsOpen U := isOpen_interior.preimage (continuous_const.sub continuous_id)
  have sub : U ∩ (K : Set E) ⊆ {y | y ∈ K ∧ q-y ∈ K} :=
    fun _ h => ⟨h.2,interior_subset h.1⟩
  have mem := closure_minimal sub (compact_lifts a).isClosed
    (op.inter_closure (show r • x ∈ U ∩ closure (K : Set E) from ⟨e,cl⟩))
  have h := PointedCone.smul_mem K (inv_nonneg.mpr hr.le) mem.1
  rwa [inv_smul_smul₀ hr.ne'] at h

theorem polar_test (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0) (x : E) :
    x ∈ PointedCone.hull ℝ V ↔
      ∀ f ∈ polar (PointedCone.hull ℝ V) q, 0 ≤ f x := by
  refine ⟨fun hx _ hf => hf.2 x hx,fun tests => ?_⟩
  let K := PointedCone.hull ℝ V
  by_contra out
  obtain ⟨f,u,bad,low⟩ := geometric_hahn_banach_point_closed K.convex
    (cone_closed a (cone_interior a many full)) out
  have hu : u < 0 := by simpa using low 0 K.zero_mem
  have nn (v) (hv : v ∈ K) : 0 ≤ f v := by
    by_contra! neg
    have h := low _ (PointedCone.smul_mem K (div_pos_of_neg_of_neg hu neg).le hv)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ neg.ne] at h
    exact lt_irrefl _ h
  have ne : f.toLinearMap ≠ 0 := by
    intro e
    have z : f x = 0 := LinearMap.congr_fun e x
    linarith
  have top : 0 < f q :=
    dual_positive a many full f.toLinearMap ne (fun v hv => nn v (PointedCone.subset_hull hv))
  let g := (f q)⁻¹ • f.toLinearMap
  have ok : g ∈ polar K q := by
    refine ⟨?_,fun v hv => ?_⟩
    · exact inv_mul_cancel₀ top.ne'
    exact mul_nonneg (inv_pos.mpr top).le (nn v hv)
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr top) (bad.trans hu)).not_ge (tests g ok)

variable {W : Type} [AddCommGroup W] [Module ℝ W] {π : E →ₗ[ℝ] W}

/-- The width test holds for every real lift, regardless of whether its
image belongs to the projected lattice. -/
theorem real_width (a : Configuration L V q c h) (p : Projection q π)
    (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0) (x : E) :
    let K : Set E := PointedCone.hull ℝ V
    π x ∈ body q K π ↔ ∀ f ∈ polar K q, ∀ g ∈ polar K q, f x - g x ≤ 1 := by
  let K : Set E := PointedCone.hull ℝ V
  constructor
  · rintro ⟨y,⟨hy,hz⟩,e⟩ f ⟨fq,hf⟩ g ⟨gq,hg⟩
    obtain ⟨r,eq⟩ := p.fiber y x e
    have nonneg := hf _ hz
    rw [map_sub,fq] at nonneg
    rw [eq,map_add,map_smul,map_add,map_smul,fq,gq]
    linarith [hg _ hy]
  intro small
  let R := (fun f : E →ₗ[ℝ] ℝ => f x) '' polar K q
  obtain ⟨v,hv⟩ := many.nonempty
  have hp : h v ∈ polar K q := ⟨(a.support v hv).2.1,cone_weak a _ hv⟩
  have existsR : R.Nonempty := ⟨_,_,hp,rfl⟩
  have bound (f) (hf : f ∈ polar K q) : f x - 1 ∈ lowerBounds R := by
    rintro _ ⟨g,hg,rfl⟩
    linarith [small f hf g hg]
  have lb : BddBelow R := ⟨_,bound _ hp⟩
  refine ⟨x - sInf R • q,⟨?_,?_⟩,by rw [map_sub,map_smul,p.axis,smul_zero,sub_zero]⟩
  · apply (polar_test a many full _).mpr
    intro f hf
    rw [map_sub,map_smul,hf.1,smul_eq_mul,mul_one]
    exact sub_nonneg.mpr (csInf_le lb ⟨_,hf,rfl⟩)
  apply (polar_test a many full _).mpr
  intro f hf
  rw [map_sub,map_sub,map_smul,hf.1,smul_eq_mul,mul_one]
  linarith [le_csInf existsR (bound _ hf)]

#print axioms real_width

end Graviterra.FirstWin

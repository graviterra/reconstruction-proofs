module
public import TetraStereo.RealWidth
public import Mathlib.Analysis.Normed.Module.Dual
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


open Filter Topology Metric
variable {K : Set E}

omit [FiniteDimensional ℝ E] in
private theorem eval_cont (x : E) : Continuous (fun f : StrongDual ℝ E => f x) :=
  continuous_id.clm_apply continuous_const

/-- A neighborhood of the top provides a norm bound on every normalized
functional. The real dual carries its usual finite-dimensional topology. -/
theorem polar_compact (top : q ∈ interior K) :
    IsCompact {f : StrongDual ℝ E | f.toLinearMap ∈ polar K q} := by
  let T := {y : E | q + y ∈ K ∧ q - y ∈ K}
  have nh : T ∈ 𝓝 (0 : E) := by
    have l : Continuous (fun y : E => q + y) := continuous_const.add continuous_id
    have r : Continuous (fun y : E => q - y) := continuous_const.sub continuous_id
    have hl : (fun y => q + y) ⁻¹' K ∈ 𝓝 (0 : E) :=
      (l.tendsto 0) (mem_interior_iff_mem_nhds.mp (by simpa using top))
    have hr : (fun y => q - y) ⁻¹' K ∈ 𝓝 (0 : E) :=
      (r.tendsto 0) (mem_interior_iff_mem_nhds.mp (by simpa using top))
    exact inter_mem hl hr
  apply isCompact_iff_isClosed_bounded.mpr
  constructor
  · change IsClosed {f : StrongDual ℝ E | f q = 1 ∧ ∀ x ∈ K, 0 ≤ f x}
    simp only [ofPred_and,ofPred_forall]
    exact (isClosed_eq (eval_cont q) continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun _ =>
        isClosed_le continuous_const (eval_cont x))
  apply (NormedSpace.isBounded_polar_of_mem_nhds_zero ℝ nh).subset
  rintro f ⟨e,nn⟩ y ⟨plus,minus⟩
  have hi := nn _ minus
  have lo := nn _ plus
  rw [map_sub,e] at hi
  rw [map_add,e] at lo
  change ‖f.toLinearMap y‖ ≤ 1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] in
private theorem polar_convex (K : Set E) (q : E) :
    Convex ℝ {f : StrongDual ℝ E | f.toLinearMap ∈ polar K q} := by
  rintro f ⟨fe,fp⟩ g ⟨ge,gp⟩ u v hu hv he
  constructor
  · change u*f.toLinearMap q + v*g.toLinearMap q = 1
    rw [fe,ge,mul_one,mul_one,he]
  intro x hx
  exact add_nonneg (mul_nonneg hu (fp x hx)) (mul_nonneg hv (gp x hx))

/-- The set of all evaluations on an arbitrary real vector is a closed
bounded interval, including both extrema. -/
theorem polar_interval (top : q ∈ interior K) (ne : (polar K q).Nonempty)
    (x : E) : ∃ l u : ℝ, l ≤ u ∧ (fun f : E →ₗ[ℝ] ℝ => f x) '' polar K q = Icc l u := by
  let T := {f : StrongDual ℝ E | f.toLinearMap ∈ polar K q}
  let R := (fun f : StrongDual ℝ E => f x) '' T
  have eq : (fun f : E →ₗ[ℝ] ℝ => f x) '' polar K q = R := by
    ext t
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨⟨f,f.continuous_of_finiteDimensional⟩,hf,rfl⟩
    rintro ⟨f,hf,rfl⟩
    exact ⟨f.toLinearMap,hf,rfl⟩
  have hn : R.Nonempty := eq ▸ ne.image _
  have conn : IsConnected R :=
    ⟨hn,(polar_convex K q).isPreconnected.image _ (eval_cont x).continuousOn⟩
  have compact : IsCompact R := (polar_compact top).image (eval_cont x)
  have ir : R = Icc (sInf R) (sSup R) := eq_Icc_of_connected_compact conn compact
  exact ⟨_,_,nonempty_Icc.mp (ir ▸ hn),eq.trans ir⟩

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem polar_by_contacts (a : Configuration L V q c h) :
    polar (PointedCone.hull ℝ V) q =
      {f : E →ₗ[ℝ] ℝ | f q = 1 ∧ ∀ v ∈ V, 0 ≤ f v} := by
  ext f
  exact ⟨fun e => ⟨e.1,fun v hv => e.2 v (PointedCone.subset_hull hv)⟩,
    fun e => ⟨e.1,fun _ hx => nonneg_on_cone a f e.2 hx⟩⟩

variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

/-- The exact evaluation interval characterizes real projection membership.
Integral directions attain the minimum width precisely at complementary pairs. -/
theorem width_interval [NeZero n] (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) (x : E) :
    let K : Set E := PointedCone.hull ℝ V
    ∃ l u : ℝ, l ≤ u ∧ (fun f : E →ₗ[ℝ] ℝ => f x) '' polar K q = Icc l u ∧
      (π x ∈ body q K π ↔ u-l ≤ 1) ∧
      (x ∈ L → π x ≠ 0 → 1 ≤ u-l ∧
        (u-l = 1 ↔ ∃ v ∈ V, q-v ∈ V ∧ π v = π x)) := by
  let K : Set E := PointedCone.hull ℝ V
  have many := grid_contacts a p lattice
  have full := grid_full a p lattice
  obtain ⟨v,hv⟩ := many.nonempty
  have hp : h v ∈ polar K q := ⟨(a.support v hv).2.1,cone_weak a _ hv⟩
  obtain ⟨l,u,le,eq⟩ := polar_interval (cone_interior a many full) ⟨_,hp⟩ x
  refine ⟨l,u,le,eq,?_⟩
  have low (f) (hf : f ∈ polar K q) : f x ∈ Icc l u := eq ▸ mem_image_of_mem _ hf
  have test : (∀ f ∈ polar K q, ∀ g ∈ polar K q, f x - g x ≤ 1) ↔ u-l ≤ 1 := by
    constructor
    · intro h
      obtain ⟨f,hf,ef⟩ := eq.symm.subset (right_mem_Icc.mpr le)
      obtain ⟨g,hg,eg⟩ := eq.symm.subset (left_mem_Icc.mpr le)
      exact ef ▸ eg ▸ h f hf g hg
    intro h f hf g hg
    exact (sub_le_sub (low _ hf).2 (low _ hg).1).trans h
  refine ⟨(real_width a p many full x).trans test,?_⟩
  intro lx nx
  obtain ⟨⟨f,hf,g,hg,e⟩,iff⟩ :=
    width a p K PointedCone.subset_hull (cone_weak a) many.nonempty lx nx
  have ge := e.trans (sub_le_sub (low _ hf).2 (low _ hg).1)
  exact ⟨ge,⟨fun z => iff.mp (test.mpr z.le),fun r => le_antisymm (test.mp (iff.mpr r)) ge⟩⟩

#print axioms width_interval

end Graviterra.FirstWin

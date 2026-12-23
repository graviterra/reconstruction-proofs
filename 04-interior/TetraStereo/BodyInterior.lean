module
public import TetraStereo.ConeInterior
public import TetraStereo.Measure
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


variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

/- Each lift of the body lies in every normalized strip. -/
omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem body_subset_slab (a : Configuration L V q c h) (K : Set E)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) :
    body q K π ⊆ π '' slab V h := by
  apply image_mono
  rintro x ⟨hx,hy⟩ v hv
  have t := weak v hv _ hy
  rw [map_sub,(a.support v hv).2.1] at t
  exact ⟨weak v hv x hx,by linarith⟩

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem interior_body_subset_slab (a : Configuration L V q c h) (K : Set E)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) :
    interior (body q K π) ⊆ interior (π '' slab V h) :=
  interior_mono (body_subset_slab a K weak)

/-- Every nonzero projected lattice point in the body belongs to its
topological boundary, even if the chosen set of lifts is smaller. -/
theorem body_boundary (a : Configuration L V q c h) (p : Projection q π) (K : Set E)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) {z : Fin n → ℝ}
    (hz : z ∈ body q K π) (iz : z ∈ π '' (L : Set E)) (nz : z ≠ 0) :
    z ∈ frontier (body q K π) := by
  refine ⟨subset_closure hz,fun inside => ?_⟩
  have inner := interior_body_subset_slab a K weak inside
  obtain ⟨x,hx,rfl⟩ := body_subset_slab a K weak hz
  exact boundary a p hx iz nz inner

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem body_symmetric (p : Projection q π) (K : Set E) :
    ∀ z ∈ body q K π, -z ∈ body q K π := by
  rintro _ ⟨x,⟨hx,hy⟩,rfl⟩
  exact ⟨q-x,⟨hy,by simpa using hx⟩,by rw [map_sub,p.axis,zero_sub]⟩

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem body_convex (q : E) {K : Set E} (hk : Convex ℝ K) :
    Convex ℝ (body q K π) := by
  apply Convex.linear_image
  intro x hx y hy u v hu hv hsum
  refine ⟨hk hx.1 hy.1 hu hv hsum,?_⟩
  rw [show q - (u • x + v • y) = u • (q-x) + v • (q-y) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hsum,one_smul]]
  exact hk hx.2 hy.2 hu hv hsum

/- The image contains an open neighborhood of zero obtained by taking
lifts near the midpoint of the top segment. -/
omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem body_origin (p : Projection q π) (sur : Function.Surjective π)
    {K : Set E} (conv : Convex ℝ K) (zero : (0:E) ∈ K) (top : q ∈ interior K) :
    0 ∈ interior (body q K π) := by
  let x := (2:ℝ)⁻¹ • q
  have hx : x ∈ interior K := by
    simpa [x] using conv.add_smul_sub_mem_interior zero top
      (show (2:ℝ)⁻¹ ∈ Ioc (0:ℝ) 1 by norm_num)
  have he : q-x = x := by
    rw [sub_eq_iff_eq_add]
    unfold x
    rw [← add_smul,show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]
  let T := interior K ∩ (fun y => q-y) ⁻¹' interior K
  have openT : IsOpen T := isOpen_interior.inter
    (isOpen_interior.preimage (continuous_const.sub continuous_id))
  have sub : π '' T ⊆ body q K π := image_mono
    (fun _ hy => ⟨interior_subset hy.1,interior_subset hy.2⟩)
  apply interior_maximal sub (π.isOpenMap_of_finiteDimensional sur _ openT)
  exact ⟨x,⟨hx,show q-x ∈ interior K by rw [he];exact hx⟩,by simp [x,p.axis]⟩

end Graviterra.FirstWin

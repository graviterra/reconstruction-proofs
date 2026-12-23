module
public import TetraStereo.BodyInterior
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


open scoped Classical
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
private theorem coeff (a : Configuration L V q c h) {x : E} (hx : x ∈ PointedCone.hull ℝ V) :
    ∃ r : E → ℝ, (∀ v, 0 ≤ r v) ∧ (∀ v, v ∉ V → r v = 0) ∧
      (∑ v ∈ a.finite.toFinset, r v • v) = x := by
  obtain ⟨r,sub,nn,eq⟩ := PointedCone.mem_hull_set.mp hx
  have hs : r.support ⊆ a.finite.toFinset := fun _ hv => a.finite.mem_toFinset.mpr (sub hv)
  rw [Finsupp.sum_of_support_subset _ hs _ (by simp)] at eq
  exact ⟨r,nn,fun v hv => by
    by_contra ne
    exact hv (sub (Finsupp.mem_support_iff.mpr ne)),eq⟩

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem nonneg_on_cone (a : Configuration L V q c h)
    (f : E →ₗ[ℝ] ℝ) (hf : ∀ v ∈ V, 0 ≤ f v) {x : E}
    (hx : x ∈ PointedCone.hull ℝ V) : 0 ≤ f x := by
  obtain ⟨r,nn,_,rfl⟩ := coeff a hx
  rw [map_sum]
  exact Finset.sum_nonneg fun v hv => by
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (nn v) (hf v (a.finite.mem_toFinset.mp hv))

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem cone_weak (a : Configuration L V q c h) :
    ∀ v ∈ V, ∀ x ∈ PointedCone.hull ℝ V, 0 ≤ h v x :=
  fun v hv _ hx => nonneg_on_cone a (h v) (fun _ hw => a.nn (Or.inr (Or.inr hw)) hv) hx

/- A compact box of nonnegative coefficients covers the truncated cone.
Each coefficient is individually bounded by the total allowed cost. -/
omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem compact_lifts (a : Configuration L V q c h) :
    IsCompact {x | x ∈ PointedCone.hull ℝ V ∧ q-x ∈ PointedCone.hull ℝ V} := by
  let K := PointedCone.hull ℝ V
  let F := fun r : E → ℝ => ∑ v ∈ a.finite.toFinset, r v • v
  let upper := fun v => if v ∈ V then c q / c v else 0
  let B := F '' Icc 0 upper
  have compact : IsCompact B :=
    isCompact_Icc.image (show Continuous F by
      unfold F
      exact continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)
  have sub : B ⊆ (K : Set E) := by
    rintro _ ⟨r,⟨nn,_⟩,rfl⟩
    apply Submodule.sum_mem
    intro v hv
    exact PointedCone.smul_mem K (show 0 ≤ r v from nn v)
      (PointedCone.subset_hull (a.finite.mem_toFinset.mp hv))
  have mem (x) (hx : x ∈ K) (hy : q-x ∈ K) : x ∈ B := by
    have low := nonneg_on_cone a c (fun v hv => (a.level v hv).1.le) hy
    rw [map_sub] at low
    obtain ⟨r,nn,z,eq⟩ := coeff a hx
    refine ⟨r,⟨nn,?_⟩,eq⟩
    intro v
    by_cases hv : v ∈ V
    · simp only [upper,ite_eq_left hv]
      apply (le_div_iff₀ (a.level _ hv).1).mpr
      apply le_trans _ (sub_nonneg.mp low)
      rw [← eq,map_sum,← smul_eq_mul,← map_smul]
      apply Finset.single_le_sum (f := fun w => c (r w • w))
      · intro w hw
        rw [map_smul,smul_eq_mul]
        exact mul_nonneg (nn w) (a.level _ (a.finite.mem_toFinset.mp hw)).1.le
      exact a.finite.mem_toFinset.mpr hv
    simp [upper,hv,z v hv]
  have eq : {x | x ∈ K ∧ q-x ∈ K} = B ∩ (fun x => q-x) ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨mem x hx hy,mem (q-x) hy (by simpa using hx)⟩
    rintro ⟨hx,hy⟩
    exact ⟨sub hx,sub hy⟩
  exact eq.symm ▸ compact.inter_right (compact.isClosed.preimage (continuous_const.sub continuous_id))

omit [DiscreteTopology L] in
theorem compact_body (a : Configuration L V q c h) :
    IsCompact (body q (PointedCone.hull ℝ V) π) :=
  (compact_lifts a).image π.continuous_of_finiteDimensional

end Graviterra.FirstWin

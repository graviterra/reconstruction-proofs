module
public import TetraStereo.DualInterior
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

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
private theorem grid_onto (U : Submodule ℝ E)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) (sub : ∀ x ∈ L, x ∈ U) :
    U.map π = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin n)).span_eq]
  apply Submodule.span_le.mpr
  intro y hy
  have gy : y ∈ grid n := Submodule.subset_span (R := ℤ) hy
  have ly : y ∈ π '' (L : Set E) := by rw [lattice];exact gy
  obtain ⟨x,lx,rfl⟩ := ly
  exact ⟨x,sub x lx,rfl⟩

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem grid_surjective (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) :
    Function.Surjective π := by
  intro y
  have mem : y ∈ (⊤ : Submodule ℝ E).map π := by
    rw [grid_onto _ lattice (by simp)]
    trivial
  obtain ⟨x,_,e⟩ := mem
  exact ⟨x,e⟩

/- A full projected lattice together with its top fiber already
provides the real span condition required by the dual argument. -/
omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem grid_full (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) :
    ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0 := by
  intro f vanish
  have full := grid_onto (LinearMap.ker f) lattice (fun x hx => vanish x hx)
  have fq : f q = 0 := vanish _ (a.integral (Or.inr (Or.inl rfl)))
  ext x
  have hx : π x ∈ (LinearMap.ker f).map π := by rw [full];trivial
  obtain ⟨y,hy,e⟩ := hx
  obtain ⟨t,rfl⟩ := p.fiber y x e
  rw [map_add,map_smul,LinearMap.mem_ker.mp hy,fq,smul_zero,zero_add]
  rfl

/-- A nonzero projected basis vector precludes an empty contact family. -/
theorem grid_contacts [NeZero n] (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) :
    V.Nontrivial := by
  apply contacts_many a
  by_contra empty
  let f := (LinearMap.proj (0 : Fin n)).comp π
  have zero (x) (hx : x ∈ digits V q) : f x = 0 := by
    rcases hx with rfl|rfl|hx
    · exact map_zero f
    · simp [f,p.axis]
    exact (empty ⟨x,hx⟩).elim
  have ef := grid_full a p lattice f (lattice_vanish a f zero)
  obtain ⟨x,ex⟩ := grid_surjective lattice 1
  have here := LinearMap.congr_fun ef x
  simp [f,ex] at here

end Graviterra.FirstWin

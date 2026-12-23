module
public import TetraStereo.BodyCompact
public import TetraStereo.GridSpan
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


open MeasureTheory
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

/-- In a nonzero quotient with normalized lattice coordinates, the
full-span and contact nontriviality hypotheses are automatic. -/
theorem first_win_body [NeZero n] (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) :
    let K : Set E := PointedCone.hull ℝ V
    let B := body q K π
    q ∈ interior K ∧ IsCompact B ∧ Convex ℝ B ∧ (∀ z ∈ B, -z ∈ B) ∧
    (0 : Fin n → ℝ) ∈ interior B ∧
    B ∩ (grid n : Set (Fin n → ℝ)) = insert 0 (π '' {x | x ∈ V ∧ q-x ∈ V}) ∧
    (∀ z ∈ B, z ∈ grid n → z ≠ 0 → z ∈ frontier B) ∧
    interior B ∩ (grid n : Set (Fin n → ℝ)) = {0} ∧
    volume B ≤ 2 ^ n := by
  let K := PointedCone.hull ℝ V
  let B := body q K π
  have top := cone_interior a (grid_contacts a p lattice) (grid_full a p lattice)
  have inside : 0 ∈ interior B := body_origin p (grid_surjective lattice) K.convex K.zero_mem top
  have boundary' (z) (hz : z ∈ B) (gz : z ∈ grid n) (nz : z ≠ 0) : z ∈ frontier B :=
    body_boundary a p K (cone_weak a) hz (by rw [lattice];exact gz) nz
  refine ⟨top,compact_body a,body_convex q K.convex,body_symmetric p K,inside,?_,boundary',?_,
    volume_body a p lattice K (cone_weak a)⟩
  · rw [← lattice]
    exact quotient_points a p K K.zero_mem (interior_subset top) PointedCone.subset_hull (cone_weak a)
  ext z
  constructor
  · rintro ⟨hz,gz⟩
    by_contra nz
    exact (boundary' _ (interior_subset hz) gz nz).2 hz
  rintro rfl
  exact ⟨inside,(grid n).zero_mem⟩

#print axioms first_win_body

end Graviterra.FirstWin

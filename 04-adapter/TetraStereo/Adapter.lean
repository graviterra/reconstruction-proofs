module
public import TetraStereo.TransportProof
public import TetraStereo.Incident
@[expose] public section
/-! Graviterra · Transporting the ordinary lattice to simple top coordinates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Adapter
open Matrix Graviterra.EdgeIndex Graviterra.Height Graviterra.Criterion
open Replication.FiniteBudget
open scoped Classical
set_option maxHeartbeats 1200000
variable {A : Edge} {N : ℕ} {w : Fin 14 → Fin 4 → ℕ} {q : Fin 4 → ℕ}


theorem step_budget (r : Geometric N w q)
    (steps : ∀ j, ∃ i, counts q - counts (w i) = (edge A).col j) :
    ∀ j, 0 < ∑ i, A i j := by
  intro j
  obtain ⟨i,e⟩ := steps j
  have h : cost (w i) < cost q := (r.1 i).2.trans_lt r.2.1
  have h' : (cost (w i):ℝ) < cost q := by exact_mod_cast h
  have t := congrArg (fun z : Point => ∑ j, z j) e
  simp only [Pi.sub_apply,counts,Finset.sum_sub_distrib,← Nat.cast_sum,
    Matrix.col_apply,edge,Matrix.map_apply,Int.coe_castRingHom,← Int.cast_sum] at t
  unfold cost at h'
  have h'' : (0:ℝ) < ((∑ i, A i j : ℤ) : ℝ) := by linarith
  exact_mod_cast h''

theorem top_steps (reg : A.det ≠ 0)
    (steps : ∀ j, ∃ i, counts q - counts (w i) = (edge A).col j) :
    ∀ j, pull A q - unit j ∈ contact_set A w := by
  intro j
  obtain ⟨i,e⟩ := steps j
  have c : edge A *ᵥ unit j = (edge A).col j := by
    ext l
    simp [Matrix.mulVec,dotProduct,unit]
  refine (member A w _).mpr ⟨i,?_⟩
  apply Matrix.mulVec_injective_of_det_ne_zero (regular reg)
  rw [Matrix.mulVec_sub,apply_pull reg,apply_pull reg,c,← e,sub_sub_cancel]

theorem upper_bound (reg : A.det ≠ 0)
    (upper : ∀ x ∈ D w q, ∃ t : Point, 0 ≤ t ∧ edge A *ᵥ t = counts q - counts x) :
    ∀ u ∈ vertices (contact_set A w) (pull A q), ∀ i, u i ≤ pull A q i := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := (vertices_iff A w q u).mp hu
  obtain ⟨t,ht,e⟩ := upper x hx
  have et : t = pull A q - pull A x := by
    apply Matrix.mulVec_injective_of_det_ne_zero (regular reg)
    rw [Matrix.mulVec_sub,apply_pull reg,apply_pull reg,e]
  rw [et] at ht
  exact sub_nonneg.mp ht

theorem adapt (r : Geometric N w q) (reg : A.det ≠ 0) (costBound : N ≤ 29)
    (steps : ∀ j, ∃ i, counts q - counts (w i) = (edge A).col j)
    (upper : ∀ x ∈ D w q, ∃ t : Point, 0 ≤ t ∧ edge A *ᵥ t = counts q - counts x) :
    ∃ P H C q' g, Geometry (pregrid A) P H C q' g ∧ (∀ j, 0 < ∑ i, A i j) ∧
      (∀ x ∈ C, ∑ i, (edge A *ᵥ x) i ≤ 29) := by
  have conf := primal_iff.mpr r
  obtain ⟨P,H,hP,hH⟩ := class_sets reg
  obtain ⟨g,hg⟩ := transport_exposed conf reg
  refine ⟨P,H,contact_set A w,pull A q,g,
    ⟨integer_lattice A,hP,hH,?_,upper_bound reg upper,top_steps reg steps,
      fun _ lu => transport_parity conf reg lu,fun _ lu => transport_empty conf reg lu,hg⟩,
    step_budget r steps,?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := (vertices_iff _ _ _ _).mp hx
    exact pull_mem reg z
  intro x hx
  obtain ⟨i,rfl⟩ := (member A w x).mp hx
  rw [apply_pull reg]
  have h := (r.1 i).2.trans costBound
  unfold counts
  unfold cost at h
  exact_mod_cast h

/-- All hypotheses of the signed edge-index theorem follow from the original
geometric criterion and the four independent incident columns. -/
theorem adapt_edges (r : Geometric N w q) (reg : A.det ≠ 0) (costBound : N ≤ 29)
    (e : Steps w q A) :
    ∃ P H C q' g, Geometry (pregrid A) P H C q' g ∧ (∀ j, 0 < ∑ i, A i j) ∧
      (∀ x ∈ C, ∑ i, (edge A *ᵥ x) i ≤ 29) := by
  obtain ⟨steps,upper⟩ := support_of_edges r reg e
  exact adapt r reg costBound steps upper

#print axioms adapt_edges

end Graviterra.Adapter

module
public import TetraStereo.Original
public import TetraStereo.Geometric
public import TetraStereo.Adapter
public import TetraStereo.UnitBasis
public import TetraStereo.NoOrigin
@[expose] public section
/-! Graviterra · Fourteen contacts at a simple top, in the original count coordinates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Adapter
open Graviterra.Criterion Graviterra.Normal Graviterra.Smooth Graviterra.EdgeIndex
open Replication.Fourteen (P)
variable {A : Edge} {N : ℕ} {w : Family} {q : Counts}

/-- The columns of A are precisely the displacements along the incident edges,
towards the top. A priori the zero digit is allowed as another endpoint. -/
structure Incident (w : Family) (q : Counts) (A : Edge) : Prop where
  forward : ∀ p, TopEdge w q p → ∃ j, counts q - counts p = (edge A).col j
  backward : ∀ j, ∃ p, TopEdge w q p ∧ counts q - counts p = (edge A).col j

theorem steps (r : Geometric N w q) (e : Incident w q A) : Steps w q A := by
  refine ⟨e.forward,fun j => ?_⟩
  obtain ⟨p,hp,d⟩ := e.backward j
  rcases hp.1 with rfl|rfl|⟨i,rfl⟩
  · exact (no_origin r hp).elim
  · exact (hp.2.1 rfl).elim
  exact ⟨i,hp,d⟩

theorem simple_gap (r : Geometric N w q) (e : Incident w q A) (reg : A.det ≠ 0)
    (bound : N ≤ 29) : A.det.natAbs = 1 ∨ 7 ≤ A.det.natAbs ∧ A.det.natAbs ≤ 1806 := by
  obtain ⟨_,_,_,_,_,geo,pos,pay⟩ := adapt_edges r reg bound (steps r e)
  exact Pivot.edge_gap geo reg pos pay

/-- At small index the classification is forced. Any exception to the three
tables in this budget range has index at least seven and at most 1806. -/
theorem simple_alternative (r : Geometric N w q) (e : Incident w q A) (reg : A.det ≠ 0)
    (bound : N ≤ 29) :
    (A.det.natAbs = 1 ∧ N = 29 ∧ Replication.FiniteBudget.cost q = 30 ∧
      ∃ B : P ≃+ P, (∀ z, amount (B z) = amount z) ∧
        B (embed q) = lattice top ∧
        (∀ x ∈ D w q, lattice (point B x) = B (embed x)) ∧
        ∃! k : Fin 3, contacts B w = table k) ∨
    (7 ≤ A.det.natAbs ∧ A.det.natAbs ≤ 1806) := by
  rcases simple_gap r e reg bound with one|big
  · obtain ⟨_,s⟩ := basis_of_unit r one (steps r e)
    obtain ⟨n,c,_,B,_,price,t,d,k⟩ := (smooth_classification r s).2 bound
    exact Or.inl ⟨one,n,c,B,price,t,d,k⟩
  exact Or.inr big

#print axioms simple_gap
#print axioms simple_alternative
end Graviterra.Adapter

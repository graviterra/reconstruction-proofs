module
public import TetraStereo.Gaussian.AbstractWidth
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Graviterra · Nearest observed relation and the first degree

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The two-entry trajectory is the graph of the mark. Its distance from
the diagram is one minus the optimum at length two. Equality to a
member of the diagram is equivalent to a unit point mass at degree one.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General.Ladder

open Set MeasureTheory

variable (D : Ladder)

/-- Rank distance from a first-layer observation to the trajectory graph. -/
def graphDistance (p : (D.L 0).X) :=
  (D.L 0).mass p + (D.L 0).r (D.L 0).T - 2 * (D.L 0).hits p

lemma distance_zero (p : (D.L 0).X) :
    D.graphDistance p = 0 ↔ (D.L 0).e p = (D.L 0).T := by
  let L := D.L 0
  change L.r (L.e p) + L.r L.T - 2 * L.r (L.e p ⊓ L.T) = 0 ↔ L.e p = L.T
  refine ⟨fun h => ?_,fun h => by rw [h,inf_idem]; ring⟩
  have a := L.strict.monotone (inf_le_left (a := L.e p) (b := L.T))
  have b := L.strict.monotone (inf_le_right (a := L.e p) (b := L.T))
  have u : L.e p ⊓ L.T = L.e p := by
    by_contra ne
    have lt := L.strict (lt_of_le_of_ne inf_le_left ne)
    linarith
  have v : L.e p ⊓ L.T = L.T := by
    by_contra ne
    have lt := L.strict (lt_of_le_of_ne inf_le_right ne)
    linarith
  exact u.symm.trans v

lemma at_two (unit : (D.L 0).r (D.L 0).T = 1) (p : (D.L 0).X) :
    D.graphDistance p = 1 - (D.L 0).gain 0 2 p := by
  rw [graphDistance,unit,Layer.gain,Nat.cast_zero]
  ring

theorem nearest (unit : (D.L 0).r (D.L 0).T = 1) :
    IsLeast (range D.graphDistance) (1 - D.curve 2) := by
  have l : ((0:ℕ):ℝ) + 1 ≤ 2 := by norm_num
  obtain ⟨p,hp,_⟩ := D.optimum l (by norm_num)
  refine ⟨⟨p,by rw [D.at_two unit,hp]⟩,?_⟩
  rintro _ ⟨q,rfl⟩
  rw [D.at_two unit]
  exact sub_le_sub_left (D.upper l q) _

lemma top_curve (unit : (D.L 0).r (D.L 0).T = 1)
    (named : ∃ p, (D.L 0).e p = (D.L 0).T) (x : ℝ) :
    D.curve x = max (x-1) 0 := by
  rcases le_total x 1 with h|h
  · rw [D.flat h,max_eq_right (sub_nonpos.mpr h)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  refine le_antisymm ?_ ?_
  · have e := D.lip 1 x h
    rwa [D.flat le_rfl,sub_zero] at e
  obtain ⟨p,hp⟩ := named
  have l : ((0:ℕ):ℝ) + 1 ≤ x := by simpa using h
  have e := D.upper l p
  rw [Layer.gain,Layer.hits,Layer.last,Layer.mass,Layer.contact,Layer.contact,
    hp,inf_idem,(D.L 0).disjoint,(D.L 0).base,unit] at e
  simpa using e

theorem graph_iff (unit : (D.L 0).r (D.L 0).T = 1)
    {μ : Measure ℝ} (h : RealDegree.Represents μ D.curve) :
    (∃ p, (D.L 0).e p = (D.L 0).T) ↔ μ = Measure.dirac 1 := by
  constructor
  · intro named
    apply h.unique
    refine ⟨by simp,by simp,fun x => ?_⟩
    rw [integral_dirac,D.top_curve unit named]
  intro e
  have t := h.formula 2
  rw [e,integral_dirac] at t
  norm_num at t
  obtain ⟨p,hp⟩ := (D.nearest unit).1
  exact ⟨p,(D.distance_zero p).mp (hp.trans (by rw [t,sub_self]))⟩

#print axioms nearest
#print axioms graph_iff

end Graviterra.General.Ladder
end

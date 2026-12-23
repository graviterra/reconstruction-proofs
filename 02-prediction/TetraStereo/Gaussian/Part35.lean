module

public import TetraStereo.Gaussian.Part34

@[expose] public section

section ProbabilityMaskOneOrbit

/-!
# Graviterra — the full sharp uncertainty interval occurs in one orbit

The entire family is read by one fractional test length. The two
endpoints maximize the ambiguity at the same length, namely 12/5.
-/

noncomputable section
namespace Graviterra.Gaussian
open Set Function Hat Shear ScalarTerms ScalarTable ProbabilityMask ScalarIteration
  ScalarIteration.History

namespace ContinuousFamily

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X : Parameter → AddMonoid.End (Space S)}

structure Segment (D : Old (Space S)) (X : Parameter → AddMonoid.End (Space S)) : Prop where
  law : ∀ a, ProbabilityMask.Fits D a.val (X a)
  orbit : ∀ a b, SameOldOrbit D (X a) (X b)

omit [Module ℚ (Space S)] in
theorem calibrator (a : Parameter) :
    RealDegree.Bracket.family a.val (12/5) = 12/5*a.val-1 := by
  rw [RealDegree.Bracket.family,max_eq_left (by linarith only [a.property.1] :
    0 ≤ 12/5*a.val-1),max_eq_right (by linarith only [a.property.2,a.property.1] :
    12/5*(5/6-a.val)-1 ≤ 0),add_zero]

variable (h : Segment D X)
include h

theorem Segment.calibrates (a : Parameter) : curve D (X a) (12/5) = 12/5*a.val-1 := by
  rw [(h.law a).curve_eq,calibrator]

theorem Segment.separates (a b : Parameter) :
    curve D (X a) (12/5) = curve D (X b) (12/5) ↔ a = b := by
  rw [h.calibrates,h.calibrates]
  refine ⟨fun e => Subtype.ext (by linarith only [e] : a.val = b.val),?_⟩
  rintro rfl
  rfl

theorem Segment.injective : Injective X :=
  fun a b e => (h.separates a b).mp (by rw [e])

theorem Segment.samples (a b : Parameter) : potential D (X a) = potential D (X b) :=
  (h.law a).fits.2.2.2.trans (h.law b).fits.2.2.2.symm

theorem Segment.rate_range (all : ProbabilityMask.Exact D) (a : Parameter) (r : ℝ) :
    (∃ Y, Eligible D Y ∧ SameOldOrbit D (X a) Y ∧ rate D Y = r) ↔
      r ∈ RealDegree.Bracket.rangeA := by
  refine ⟨fun ⟨Y,p,_,e⟩ => (all.rates r).mp ⟨Y,p,e⟩,fun e => ?_⟩
  exact ⟨_,(h.law ⟨r,e⟩).fits,h.orbit a _,(h.law ⟨r,e⟩).exact_rate⟩

theorem Segment.observation_range (all : ProbabilityMask.Exact D) (a : Parameter) (q y : ℝ) :
    (∃ Y, Eligible D Y ∧ SameOldOrbit D (X a) Y ∧ curve D Y q = y) ↔
      y ∈ Icc (RealDegree.Bracket.low q) (RealDegree.Bracket.high q) := by
  refine ⟨fun ⟨Y,p,_,e⟩ => (all.readings q y).mp ⟨Y,p,e⟩,fun e => ?_⟩
  obtain ⟨b,hb,g⟩ := RealDegree.Bracket.through e.1 e.2
  exact ⟨_,(h.law ⟨b,hb⟩).fits,h.orbit a _,(congrFun (h.law ⟨b,hb⟩).curve_eq q).trans g⟩

#print axioms calibrator
#print axioms Segment.calibrates
#print axioms Segment.separates
#print axioms Segment.injective
#print axioms Segment.samples
#print axioms Segment.rate_range
#print axioms Segment.observation_range

end ContinuousFamily
open ContinuousFamily

theorem Selection.segment {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
    {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)] {D : Old (V I u hu)}
    (s : Selection D) : Segment D (member I u hu) :=
  ⟨fits s,ContinuousFamily.orbit s⟩

theorem Seven.one_orbit (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop) :
    let _ := scalars Seven.Γ u hu
    Segment (observed Seven.Γ u hu) (member Seven.Γ u hu) ∧
      ProbabilityMask.Exact (observed Seven.Γ u hu) := by
  let _ := scalars Seven.Γ u hu
  exact ⟨(maximal_selection _ u hu).segment,(maximal_selection _ u hu).interval⟩

#print axioms Selection.segment
#print axioms Seven.one_orbit

end Graviterra.Gaussian
end

end ProbabilityMaskOneOrbit

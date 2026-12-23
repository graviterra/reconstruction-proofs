module
public import TetraStereo.Gaussian.AbstractGraph
@[expose] public section
noncomputable section
namespace Graviterra.General
open Set MeasureTheory

/-- Envelope of all test lines once their first admissible length is reached. -/
def optimum {W : Type} [Zero W] {X : W → W} (C : Columns W X) (x : ℝ) :=
  sSup (insert 0 {a : ℝ | ∃ n : ℕ, (n:ℝ)+1 ≤ x ∧ ∃ p, (C.L n).gain n x p = a})

/-- The normalized fractional law for arbitrary complete ranked columns.
The integral gives the observed optimum at every length, with a greatest
maximizing relation. At each finite width the maximum scales by that width.
The value at two gives the distance from the graph to the nearest observed relation and detects
an observed mark by a unit mass at one. -/
theorem fractional_prediction {W : Type} [Zero W] {X : W → W} (C : Columns W X)
    (unit : (C.L 0).r (C.L 0).T = 1) :
    ConvexOn ℝ univ (optimum C) ∧ Monotone (optimum C) ∧
    (∀ x y, x ≤ y → optimum C y - optimum C x ≤ y-x) ∧
    ∃! μ : Measure ℝ, μ (Iio 1) = 0 ∧ μ univ ≤ 1 ∧
      (∀ x, optimum C x = ∫ t, max (x-t) 0 ∂μ) ∧
      (∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
        ∃ p : (C.L n).X, (C.L n).gain n x p = optimum C x ∧
          (∀ q, (C.L n).gain n x q ≤ optimum C x) ∧
          ∀ q, optimum C x ≤ (C.L n).gain n x q → q ≤ p) ∧
      (∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
        ∀ (J : Type) [Fintype J] (H : Width (C.L n) (Word W n) J (C.view n)),
          IsGreatest {y : ℝ | ∃ P, H.old P ∧ H.gain n x P = y}
            (Fintype.card J * optimum C x)) ∧
      IsLeast (range fun p => (C.L 0).mass p + (C.L 0).r (C.L 0).T - 2 * (C.L 0).hits p)
        (1 - optimum C 2) ∧
      ((∃ p, (C.L 0).e p = (C.L 0).T) ↔ μ = Measure.dirac 1) := by
  let D := C.ladder
  obtain ⟨μ,h,uniq⟩ := D.profile.representation
  refine ⟨D.convex,D.increasing,D.lip,μ,⟨h.support,h.total,h.formula,?_,
    C.optimal_width,D.nearest unit,D.graph_iff unit h⟩,fun _ e => uniq _ ⟨e.1,e.2.1,e.2.2.1⟩⟩
  intro n x hl hr
  obtain ⟨p,hp,_,largest⟩ := D.optimum hl hr
  exact ⟨p,hp,D.upper hl,largest⟩

#print axioms fractional_prediction
end Graviterra.General
end

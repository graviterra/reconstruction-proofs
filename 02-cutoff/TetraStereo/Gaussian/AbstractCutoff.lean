module
public import TetraStereo.Gaussian.AbstractReadout
/-!
# Graviterra · Operational prediction on abstract ranked experiments

Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.General
open Set MeasureTheory Reach

/-- Graviterra. The residual rank identity, the exact cutoff and projected
score estimate, and the abstract fractional prediction law. The last
clause does not require an avoiding reference. -/
theorem operational_prediction :
    (∀ (E V : Type) [AddCommGroup E] [AddCommGroup V] (M : Rank E) (N : Rank V)
      (P : AddSubgroup E) (B A : E →+ V) (Z : AddSubgroup V),
      Limit N (chain P B A) Z → M.good P → Linear M N B → Linear M N A →
      (∀ y, test P B A Z 0 y ↔ y ∈ Z) ∧
      (N.r (P.map B ⊔ Z) - N.r Z = M.r P - M.r (part P B Z)) ∧
      (N.r (P.map B ⊔ Z) - N.r Z ≤ N.r (P.map B)) ∧
      ∀ T : V →+ V, Linear M N (A - T.comp B) →
        (∀ n, ∀ v ∈ chain P B A n, T v ∈ chain P B A n) → (∀ v ∈ Z, T v ∈ Z) →
        (∀ x, test P B A Z x (T x) ↔ x ∈ (success P B A T).map B ⊔ Z) ∧
        M.r (success P B A T) = M.r (part P B Z) - N.r Z + excess N P B A Z T) ∧
    (∀ (I : Type) (F : I → Experiment), IsLeast (feasible F) (rate F) ∧ rate F ≤ 1) ∧
    (∀ (I W : Type) [Zero W] (X : W → W) (C : Columns W X)
      (F : I → Experiment) (width : I → ℕ), Paths C F width →
      (∀ i q, 1 ≤ q → q * (F i).wins - (F i).budget ≤ width i * optimum C q) ∧
      (∀ i j (R : Readout F width i j) q, 1 ≤ q →
        q * |R.value (F i).T - R.value (F i).U| ≤ (F i).input + width i * optimum C q) ∧
      (Unary C F → ∀ q, optimum C q = 0 ↔ q * rate F ≤ 1)) ∧
    ∀ (W : Type) [Zero W] (X : W → W) (C : Columns W X), (C.L 0).r (C.L 0).T = 1 →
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
  refine ⟨?_,fun _ F => ⟨optimal F,(optimal F).2 (unit_feasible F)⟩,?_,?_⟩
  · intro E V _ _ M N P B A Z l p b a
    exact l.quotient p b a
  · intro I W _ X C F width h
    exact ⟨fun i _ hq => h.forward i hq,fun _ _ R _ hq => estimate h R hq,cutoff h⟩
  intro W _ X C unit
  exact fractional_prediction C unit

#print axioms operational_prediction
end Graviterra.General
end

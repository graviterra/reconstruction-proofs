module
public import TetraStereo.SweepDefs

/-!
# Graviterra · Evaluations in coordinates indexed by a distinguished row basis
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Sweep
open Finset
variable {D : Finset ℕ}

def valD (b : ℕ → ↥D → ℤ) (x : ↥D → ℝ) (i : ℕ) : ℝ :=
  ∑ j, (b i j : ℝ) * x j

def validD (b : ℕ → ↥D → ℤ) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x : ↥D → ℝ, (∀ i ∈ S, valD b x i = 0) ∧
    ∀ i ∈ range n, i ∉ S → 0 < valD b x i

end Graviterra.Sweep
end

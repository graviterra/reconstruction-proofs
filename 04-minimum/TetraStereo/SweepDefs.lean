module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section
/-!
# Graviterra · Signed patterns of a finite integer row system
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset

def value {d : ℕ} (a : ℕ → Fin (d+1) → ℤ) (x : Fin (d+1) → ℝ) (i : ℕ) : ℝ :=
  ∑ j, (a i j:ℝ)*x j

def valid {d : ℕ} (a : ℕ → Fin (d+1) → ℤ) (p : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x : Fin (d+1) → ℝ, (∀ i ∈ S, value a x i = 0) ∧
    ∀ i ∈ Finset.range p, i ∉ S → 0 < value a x i

end Graviterra.Sweep
end

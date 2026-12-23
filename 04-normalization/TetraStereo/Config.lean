module
public import TetraStereo.Replication.Geometry
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
/-!
# Graviterra · A geometric criterion at the parity ceiling
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Criterion
open Finset
open Replication.FiniteBudget
variable {I J : Type} [Fintype J]
set_option maxHeartbeats 900000

def D (w : I → J → ℕ) (q : J → ℕ) : Set (J → ℕ) := {x | x = 0 ∨ x = q ∨ ∃ i, x = w i}

def Hull (A : Set (J → ℕ)) (x : J → ℕ) :=
  ∀ f : J → ℝ, ∀ b : ℝ, (∀ y ∈ A, b ≤ total f y) → b ≤ total f x

def Config (N : ℕ) (w : I → J → ℕ) (q : J → ℕ) :=
  (∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) ∧ N < cost q ∧
  (∀ p : Finset J, ∃ x ∈ D w q, oddSet x = p) ∧
  (∀ x, Hull (D w q) x → x ∈ D w q) ∧
  (∃ g : I → J → ℝ, (∀ i, total (g i) (w i) = 0) ∧
    (∀ i j, i ≠ j → 0 < total (g i) (w j)) ∧ (∀ i, 0 < total (g i) q))

def Critical (N : ℕ) (v : I → J → ℝ) :=
  (∀ x, 0 < cost x → cost x ≤ N → ¬ ∀ i, 0 < total (v i) x) ∧
  (∀ i, ∃ x, 0 < cost x ∧ cost x ≤ N ∧ ∀ j, j ≠ i → 0 < total (v j) x)

def ExitBy (R : ℕ) (v : I → J → ℝ) :=
  ∃ x, 0 < cost x ∧ cost x ≤ R ∧ ∀ i, 0 < total (v i) x

end Graviterra.Criterion

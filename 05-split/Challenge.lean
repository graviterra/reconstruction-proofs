module
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
/-! Graviterra · The simultaneous integer split criterion of Paper 5, Section 8.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra -/
namespace Replication.GraphMargin
open Finset

structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

variable {I : Type*} [Fintype I]
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i

variable [DecidableEq I]

theorem split_order_weighted (G : Graph I) (d : I → I → ℕ) (c : I → ℕ)
    (bounds : ∀ i j, i ≠ j → G.q i j ≤
      d i j / (1 + ∑ t ∈ univ.erase i, d j t) +
      d j i / (1 + ∑ t ∈ univ.erase j, d i t)) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * paths G f i) ≤ ∑ i, c i * (1 + ∑ j, d i j) := by
  sorry

theorem split_order (G : Graph I) (d : I → I → ℕ)
    (bounds : ∀ i j, i ≠ j → G.q i j ≤
      d i j / (1 + ∑ t ∈ univ.erase i, d j t) +
      d j i / (1 + ∑ t ∈ univ.erase j, d i t)) :
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, paths G f i) ≤ ∑ i, (1 + ∑ j, d i j) := by
  sorry

theorem split_budget (G : Graph I) (d : I → I → ℕ) (N : I → ℕ)
    (zero : ∀ i, d i i = 0)
    (rows : ∀ i, 1 + ∑ j, d i j ≤ N i)
    (floors : ∀ i j, i ≠ j → G.q i j ≤
       d i j / ((1 + ∑ t, d j t) - d j i) +
       d j i / ((1 + ∑ t, d i t) - d i j)) :
    ∀ c : I → ℕ, ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * paths G f i) ≤ ∑ i, c i * N i := by
  sorry
end Replication.GraphMargin

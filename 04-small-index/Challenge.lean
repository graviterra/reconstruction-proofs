module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-!
# Graviterra · Small-index superlattices of the empty unit simplex
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.SmallIndex
open Finset

abbrev Point := Fin 4 → ℝ
abbrev Circle := AddCircle (1:ℝ)
abbrev Torus := Fin 4 → Circle

def modOne : Point →+ Torus where
  toFun x i := (x i : Circle)
  map_zero' := by ext i;simp
  map_add' x y := by ext i; simp

def ht (x : Point) := ∑ i, x i
def Box (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i < 1
def part (x : Point) : Point := fun i => Int.fract (x i)

structure Lattice (L : AddSubgroup Point) (P : Finset Point) : Prop where
  integers : ∀ v : Fin 4 → ℤ, (fun i => (v i : ℝ)) ∈ L
  all : ∀ x, x ∈ P ↔ x ∈ L ∧ Box x
  empty : ∀ u ∈ L, Box u → u ≠ 0 → 1 < ht u

variable {L : AddSubgroup Point} {P : Finset Point}

theorem quotient_card (r : Lattice L P) : Nat.card ↥(L.map modOne) = P.card := by
  sorry

theorem no_two_exponent (r : Lattice L P) (size : 2 < P.card) :
    AddMonoid.exponent ↥(L.map modOne) ≠ 2 := by
  sorry

theorem cyclic (r : Lattice L P) (size : P.card ≤ 6) :
    IsAddCyclic ↥(L.map modOne) := by
  sorry

theorem generator (r : Lattice L P) (size : P.card ≤ 6) :
    ∃ g ∈ P, (∀ i, ∃ a : ℕ, a < P.card ∧ g i = (a:ℝ) / P.card) ∧
      P = (range P.card).image (fun k => part (k • g)) := by
  sorry

theorem rows (r : Lattice L P) (size : P.card ≤ 6) :
    ∃ a : Fin 4 → ℕ, (∀ i, a i < P.card) ∧
      P = (range P.card).image (fun k i => ((k*a i%P.card:ℕ):ℝ) / P.card) ∧
      ∀ k : ℕ, 0 < k → k < P.card → P.card < ∑ i, (k*a i) % P.card := by
  sorry

end Graviterra.SmallIndex

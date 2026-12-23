module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Graviterra · Affine first-layer optimum. -/
@[expose] public section
noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ}

def cost (c : J → ℕ) := ∑ j, c j

def Word (J : Type*) [Fintype J] (N : ℕ) :=
  { c : J → ℕ // 0 < cost c ∧ cost c ≤ N }

instance wordFintype : Fintype (Word J N) := by
  classical
  let f : Word J N → (J → Fin (N+1)) := fun w j =>
    ⟨w.val j, Nat.lt_succ_of_le ((single_le_sum (f := w.val)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans w.property.2)⟩
  refine Fintype.ofInjective f ?_
  intro w u he
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun he j)

def total (v : J → ℝ) (c : J → ℕ) : ℝ := ∑ j, (c j : ℝ) * v j

def avg (v : I → J → ℝ) (i : I) (w : Word J N) :=
  total (v i) w.val / (cost w.val : ℝ)

def wins (v : I → J → ℝ) (n : ℕ) : Finset (Word J n) := by
  classical
  exact univ.filter fun w => ∀ i, 0 < avg v i w

def vec (w : Word J N) : J → ℝ := fun j => (w.val j : ℝ)

end Replication.FiniteBudget

namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- A gain row is the root score minus a rival's score. -/
def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

def affineRank (s : Finset (Word D N)) :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range fun w : ↥s => vec w.val))

end Graviterra.Uniform

namespace Graviterra.RankPrice
open Finset Replication.FiniteBudget Graviterra.Uniform
open scoped Classical

def entrants (d N : ℕ) : Set ℕ :=
  {m | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = m ∧ Premise N g ∧
    (wins g (N+1)).Nonempty ∧ d-2 ≤ affineRank (wins g (N+1))}


theorem upper_bound (d N : ℕ) (hd : 2 ≤ d) (m : ℕ) (h : m ∈ entrants d N) :
    m ≤ 2^d-d := by
  sorry

theorem attained (k B : ℕ) (pos : 0 < k) (big : k ≤ B) :
    2^(k+1)-(k+1) ∈ entrants (k+1) (2*B) := by
  sorry

theorem affine_optimum (d N : ℕ) (dim : 2 ≤ d) (even : Even N) (time : 2*(d-1) ≤ N) :
    IsGreatest (entrants d N) (2^d-d) := by
  sorry

theorem six_probe_affine : IsGreatest (entrants 6 10) 58 := by
  sorry

end Graviterra.RankPrice
end

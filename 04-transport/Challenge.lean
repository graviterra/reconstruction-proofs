module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ}

def cost (c : J → ℕ) := ∑ j, c j

def Word (J : Type*) [Fintype J] (N : ℕ) :=
  { c : J → ℕ // 0 < cost c ∧ cost c ≤ N }

def total (v : J → ℝ) (c : J → ℕ) : ℝ := ∑ j, (c j : ℝ) * v j

end Replication.FiniteBudget
end

/-!
# Graviterra · The finite premise problem and a win at the next budget
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- A gain row is the root score minus a rival's score. -/
def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

/-- Each rival has a private strict win. The root wins on a word of cost exactly N+1. -/
def Exits (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, total (g i) x.val < 0 ∧
    ∀ j, j ≠ i → 0 < total (g j) x.val) ∧
  ∃ q : D → ℕ, cost q = N+1 ∧ ∀ i, 0 < total (g i) q

def H (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Premise N g}

def J (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Exits N g}

end Graviterra.Uniform
end

namespace Graviterra.Cost
open Replication.FiniteBudget Graviterra.Uniform Finset
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {M : ℕ}
variable {W : Type}
def primitive (w : W → ℕ) := ∀ p : ℕ, Nat.Prime p → ¬ ∀ i, p ∣ w i
def win (h : I → D → ℝ) (x : D → ℕ) := ∀ i, 0 < total (h i) x

omit [Fintype I] in
theorem first (h : I → D → ℝ) (late : ∀ x, win h x → M < cost x)
    (seed : ∃ y, win h y ∧ cost y ≤ M+M) :
    ∃ L, M < L ∧ L ≤ M + M ∧ (∀ x, win h x → L ≤ cost x) ∧
    ∃ F : Finset (D → ℕ), F.Nonempty ∧ (∀ x, x ∈ F ↔ win h x ∧ cost x = L) ∧
      ∀ x ∈ F, primitive x := by
  sorry

theorem transport [Nontrivial I] (g : I → D → ℝ) (p : Premise M g)
    (dim : 3 ≤ Fintype.card D) :
    ∃ K : ℕ, ∀ N, K ≤ N → Fintype.card I ≤ J (Fintype.card D) N := by
  sorry

theorem stabilization (d : ℕ) (hd : 3 ≤ d) :
    ∃ M : ℕ, 0 < M ∧ (∀ n, 0 < n → H d n ≤ H d M) ∧
      ∃ K : ℕ, ∀ N, K ≤ N → J d N = H d M ∧ H d N = H d M := by
  sorry

end Graviterra.Cost
namespace Graviterra.Cost
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

def size (x : J → ℕ) : ℕ := ∑ i, x i
def val (w x : J → ℕ) : ℕ := ∑ i, w i * x i
def lift (x : J → ℕ) : J → ℤ := fun i => x i

def Realizes (w : J → ℕ) (e : (J → ℤ) ≃ₗ[ℤ] (J → ℤ)) : Prop :=
  ∀ x : J → ℕ, ∃ y, e (lift x) = lift y ∧ size y = val w x

theorem realize (w : J → ℕ) (pos : ∀ i, 0 < w i) (prim : primitive w) :
    ∃ e, Realizes w e := by
  sorry

theorem move (F : Finset (J → ℕ)) (live : F.Nonempty) (L : ℕ) (pos : 0 < L)
    (level : ∀ x ∈ F, size x = L) (all : ∀ x ∈ F, primitive x)
    (a j k : J) (aj : a ≠ j) (ak : a ≠ k) (jk : j ≠ k) :
    ∃ q ∈ F, ∃ K : ℕ, ∀ T : ℕ, K ≤ T →
      ∃ w : J → ℕ, (∀ i, 0 < w i) ∧ primitive w ∧
      (∃ e, Realizes w e) ∧ val w q = T ∧
      (∀ x, size x < L → val w x < T) ∧
      (∀ x, L < size x → T < val w x) ∧
      ∀ x ∈ F, x ≠ q → T < val w x := by
  sorry

end Graviterra.Cost

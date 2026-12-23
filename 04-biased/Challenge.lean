module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Option

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Prod

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Floor.Ring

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

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- Each rival has a private strict win. The root wins on a word of cost exactly N+1. -/
def Exits (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, total (g i) x.val < 0 ∧
    ∀ j, j ≠ i → 0 < total (g j) x.val) ∧
  ∃ q : D → ℕ, cost q = N+1 ∧ ∀ i, 0 < total (g i) q

def J (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Exits N g}

def B (d n : ℕ) := ∑ i ∈ range (min d n + 1), Nat.choose d i

namespace Fair

abbrev Sub (d : ℕ) := Finset (Fin d)

def ratio {X : Type} [Fintype X] (S : Finset X) : ℝ :=
  (S.card : ℝ) / Fintype.card X

variable {d : ℕ}

def extensions (N : ℕ) (A : Sub d) := univ.filter (fun S : Sub d => A ⊆ S ∧ S.card ≤ N)

end Fair

namespace Biased
open Fair (Sub ratio extensions)
open Finset
open scoped Classical
variable {d N L M : ℕ}

abbrev Color (d L : ℕ) := Fin d → Fin (L+1)
abbrev Draw (d L M : ℕ) := Fin M → Color d L

def block (x : Color d L) := univ.filter fun j => x j = 0

def miss (L : ℕ) (A : Sub d) : Finset (Color d L) :=
  Fintype.piFinset fun i => if i ∈ A then univ.erase 0 else univ

def single (L : ℕ) (A : Sub d) (i : Fin d) : Finset (Color d L) :=
  Fintype.piFinset fun j => if j = i then {0} else if j ∈ A then univ.erase 0 else univ

def singles (L : ℕ) (A : Sub d) := A.biUnion (single L A)

def q (L : ℕ) : ℝ := (L:ℝ) / (L+1)

def avoid (M : ℕ) (E : Finset (Color d L)) : Finset (Draw d L M) :=
  Fintype.piFinset (fun _ => univ \ E)

def count (d N L : ℕ) : ℕ :=
  ⌈(q L ^ N)⁻¹ * (L / ((N-L:ℕ):ℝ)) * (((L+3:ℕ):ℝ) * Real.log (d+1))⌉₊

def bad (N L M : ℕ) (A : Sub d) :=
  (univ \ avoid M (miss L A)) ∪ (extensions N A).biUnion (fun S => avoid M (singles L S))

def loss (d N L : ℕ) : ℝ :=
  Real.exp 1 * (L / ((N-L:ℕ):ℝ)) * (((L+3:ℕ):ℝ) * Real.log (d+1)) +
    q L ^ (N-L) + ((d+1:ℝ)^3)⁻¹

theorem miss_iff (A : Sub d) (x : Color d L) :
    x ∈ miss L A ↔ ¬ (block x ∩ A).Nonempty := by
  sorry

theorem singles_iff (A : Sub d) (x : Color d L) :
    x ∈ singles L A ↔ (block x ∩ A).card = 1 := by
  sorry

theorem miss_ratio (L : ℕ) (A : Sub d) : ratio (miss L A) = q L ^ A.card := by
  sorry

theorem single_ratio (A : Sub d) (p : 0 < L) (n : 0 < A.card) :
    ratio (singles L A) = (A.card : ℝ) / L * q L ^ A.card := by
  sorry

theorem singleton_probability (A : Sub d) (p : 0 < L) (n : 0 < A.card) :
    ratio (singles L A) = (A.card : ℝ) * (1 / (L+1:ℝ)) * q L ^ (A.card-1) := by
  sorry

theorem exclusion (A : Sub d) (L M : ℕ) :
    ratio (univ \ avoid M (miss L A)) ≤ (M:ℝ) * q L ^ A.card := by
  sorry

theorem no_single (S : Sub d) (M : ℕ) (pos : 0 < L) (le : L < N)
    (lo : N-L ≤ S.card) (hi : S.card ≤ N) :
    ratio (avoid M (singles L S)) ≤ Real.exp (-((M:ℝ) * (((N-L:ℕ):ℝ) / L * q L ^ N))) := by
  sorry

theorem binomial (d L : ℕ) : B d L ≤ (d+1)^L := by
  sorry

theorem cost (d : ℕ) (pos : 0 < L) (le : L < N) :
    (count d N L : ℝ) * q L ^ (N-L) ≤
      Real.exp 1 * (L / ((N-L:ℕ):ℝ)) * (((L+3:ℕ):ℝ) * Real.log (d+1)) + q L ^ (N-L) := by
  sorry

theorem escape (d : ℕ) (pos : 0 < L) (le : L < N) :
    Real.exp (-((count d N L:ℝ) * (((N-L:ℕ):ℝ) / L * q L ^ N))) ≤
      ((d+1:ℝ) ^ (L+3))⁻¹ := by
  sorry

theorem power (pos : 0 < L) (le : L ≤ N) : q L ^ (N-L) ≤ (L : ℝ) / N := by
  sorry

theorem power_exp (N L : ℕ) :
    q L ^ (N-L) ≤ Real.exp (-(((N-L:ℕ):ℝ) / ((L:ℝ)+1))) := by
  sorry

theorem loss_bound (A : Sub d) (pos : 0 < L) (le : L < N) (lo : N-L ≤ A.card) :
    ratio (bad N L (count d N L) A) ≤ loss d N L := by
  sorry

theorem explicit (pos : 0 < L) (small : 2*L < N) (early : N < d) :
    loss d N L ≤ 26 * (L:ℝ)^2 * Real.log (d+1) / N := by
  sorry

theorem retain (F : Finset (Sub d)) (band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N)
    (pos : 0 < L) (small : 2*L < N) (early : N < d) :
    ∃ G ⊆ F, ∃ U : Finset (Sub d), U.card ≤ count d N L ∧
      (∀ A ∈ G, ∀ b ∈ U, (b ∩ A).Nonempty) ∧
      (∀ A ∈ G, ∀ S, A ⊆ S → S.card ≤ N → ∃ b ∈ U, (b ∩ S).card = 1) ∧
      (1-loss d N L) * F.card ≤ (G.card : ℝ) ∧
      (1 - 26 * (L:ℝ)^2 * Real.log (d+1) / N) * F.card ≤ (G.card : ℝ) := by
  sorry

theorem lower (F : Finset (Sub d)) (band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N)
    (pos : 0 < L) (small : 2*L < N) (lt : N < d) :
    (1-loss d N L) * F.card ≤ J d N ∧
    (1 - 26 * (L:ℝ)^2 * Real.log (d+1) / N) * F.card ≤ J d N := by
  sorry

theorem full_band (pos : 0 < L) (small : 2*L < N) (lt : N < d) :
    (1 - 26 * (L:ℝ)^2 * Real.log (d+1) / N) *
      ((B d N : ℝ) - B d (N-L-1)) ≤ J d N := by
  sorry

end Biased
end Graviterra.Uniform

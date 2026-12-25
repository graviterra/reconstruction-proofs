module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Graviterra · First winning layers and normalized geometry -/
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

def wordRank (s : Finset (Word J N)) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range fun w : ↥s => vec w.val))

end Replication.FiniteBudget

namespace Graviterra.Scores
variable {D : Type} [Fintype D]
def score (v x : D → ℕ) := ∑ j, x j * v j

end Graviterra.Scores

namespace Graviterra.Uniform
open Finset Replication.FiniteBudget Graviterra.Scores
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

/-- Every word of cost 1 through N is blocked. For each rival there is one such
word on which it beats the root strictly and the root beats every other rival strictly.
On some word of cost exactly N+1 the root beats every rival strictly. -/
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

def indicator (A : Finset D) (i : D) : ℕ := if i ∈ A then 1 else 0

def vect (x : D → ℕ) : D → ℝ := fun i => x i

def mass : (D → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

def Thin (N : ℕ) (V : I → D → ℕ) (A : Finset I) : Prop :=
  ∀ (x : Word D N) (a : I → ℝ), (∀ j, 0 ≤ a j) →
    ∑ j, a j • vect (V j) = vect x.val →
    ∀ i, 0 < a i → i ∈ A ∧ ∀ j, 0 < a j → j = i

def affineRank (s : Finset (Word D N)) :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range fun w : ↥s => vec w.val))

def frequency (x : Word D N) : D → ℝ := (cost x.val : ℝ)⁻¹ • vect x.val

def EmptyFrequencies (v : I → Word D N) : Prop :=
  ∀ (x : Word D N) (b : I → ℝ), (∀ i, 0 ≤ b i) → ∑ i, b i = 1 →
    ∑ i, b i • frequency (v i) = frequency x →
    ∀ i, 0 < b i → ∀ j, 0 < b j → j = i


theorem simultaneous_extension (g : I → D → ℝ) (p : Premise N g) :
    ∃ (K : Type) (_ : Fintype K) (f : K → D → ℝ), Fintype.card I ≤ Fintype.card K ∧
      Premise N f ∧ ∀ A : Finset D, A.card = N+1 → ∀ k, 0 < total (f k) (indicator A) := by
  sorry

theorem maximum_attained (d N : ℕ) :
    ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
      Fintype.card D = d ∧ Fintype.card I = H d N ∧ Premise N g := by
  sorry

theorem simultaneous_natural (d N : ℕ) (h : N < d) :
    J d N = H d N ∧
    ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (r : D → ℕ) (s : I → D → ℕ),
      Fintype.card D = d ∧ Fintype.card I = H d N ∧
      (∀ w : Word D N, ∃ i, score r w.val < score (s i) w.val) ∧
      (∀ i, ∃ w : Word D N, score r w.val < score (s i) w.val ∧
        ∀ j, j ≠ i → score (s j) w.val < score r w.val) ∧
      ∀ A : Finset D, A.card = N+1 → ∀ i, score (s i) (indicator A) < score r (indicator A) := by
  sorry

omit [Fintype I] in
theorem single_probe_permanent (hd : Fintype.card D = 1) (hN : 0 < N) (g : I → D → ℝ)
    (blocked : ∀ w : Word D N, ∃ i, total (g i) w.val ≤ 0) :
    ∃ i, ∀ q : D → ℕ, total (g i) q ≤ 0 := by
  sorry

theorem single_probe_exact (N : ℕ) (hN : 0 < N) :
    H 1 N = 1 ∧ J 1 N = 0 ∧
      ∀ (I D : Type) [Fintype D] (g : I → D → ℝ), Fintype.card D = 1 → ¬Exits N g := by
  sorry

theorem mass_rank (s : Set (D → ℝ)) (ne : s.Nonempty) (c : ℝ) (hc : c ≠ 0)
    (hm : ∀ x ∈ s, mass x = c) :
    Module.finrank ℝ (Submodule.span ℝ s) = Module.finrank ℝ (vectorSpan ℝ s) + 1 := by
  sorry

omit [Fintype I] in
theorem winning_layer (g : I → D → ℝ) (p : Premise N g) :
    ∀ w ∈ wins g (N+1), cost w.val = N+1 := by
  sorry

theorem affine_penalty (g : I → D → ℝ) (p : Premise N g) (ne : (wins g (N+1)).Nonempty) :
    wordRank (wins g (N+1)) = affineRank (wins g (N+1)) + 1 ∧
      Fintype.card I + affineRank (wins g (N+1)) + 1 ≤ 2 ^ Fintype.card D - 1 := by
  sorry

theorem frequency_normalized (x : Word D N) :
    (∀ j, 0 ≤ frequency x j) ∧ ∑ j, frequency x j = 1 := by
  sorry

omit [Fintype I] in
theorem frequency_score (x : Word D N) (g : I → D → ℝ) (i : I) :
    ∑ j, frequency x j * g i j = avg g i x := by
  sorry

theorem normalize_iff (v : I → Word D N) :
    Thin N (fun i => (v i).val) univ ↔ EmptyFrequencies v := by
  sorry

theorem frequency_hull (v : I → Word D N) (h : EmptyFrequencies v) (x : Word D N) :
    frequency x ∈ convexHull ℝ (Set.range fun i => frequency (v i)) ↔
      ∃ i, frequency (v i) = frequency x := by
  sorry

theorem frequency_maximum (d N : ℕ) :
    IsGreatest {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (v : I → Word D N),
      Fintype.card D = d ∧ Fintype.card I = n ∧ EmptyFrequencies v} (H d N) := by
  sorry

end Graviterra.Uniform
end

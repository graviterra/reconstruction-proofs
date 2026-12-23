module
public import Mathlib.Data.Fintype.Option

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

/-- A gain row is the root score minus a rival's score. -/
def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

end Graviterra.Uniform
end

/-!
# Graviterra · Finite natural scores and permanent domination
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Scores
open Finset Replication.FiniteBudget Graviterra.Uniform
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- Total score of an integer count word under a natural row. -/
def score (v x : D → ℕ) := ∑ j, x j * v j

/-!
# Graviterra · Strict priorities and the three independent wins
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

def closedBy (s : I → D → ℕ) (m : ℕ) (A : Set I) : Set I :=
  {i | ∀ x : Word D m, ∃ j ∈ A, score (s i) x.val ≤ score (s j) x.val}

def anti (s : I → D → ℕ) (m : ℕ) : Prop :=
  ∀ A i j, i ∉ closedBy s m A → j ∉ closedBy s m A →
    i ∈ closedBy s m (insert j A) → j ∈ closedBy s m (insert i A) → i = j

theorem refine_order (s : I → D → ℕ) (T : ℕ) :
    ∃ t : I → D → ℕ, ∀ x : Word D T,
      Function.Injective (fun i => score (t i) x.val) ∧
      ∀ i j, score (s i) x.val < score (s j) x.val →
        score (t i) x.val < score (t j) x.val := by
  sorry

omit [Fintype I] in
theorem strict_anti (s : I → D → ℕ) (m : ℕ)
    (inj : ∀ x : Word D m, Function.Injective (fun i => score (s i) x.val)) :
    anti s m := by
  sorry

theorem all_prefixes (g : I → D → ℝ) (base : Premise N g)
    (exit : ∃ q, cost q = N+1 ∧ ∀ i, 0 < total (g i) q) :
    ∃ t : Option I → D → ℕ,
      (∀ x : Word D (N+1), Function.Injective (fun a => score (t a) x.val)) ∧
      (∀ x : Word D N, ∃ i, score (t none) x.val < score (t (some i)) x.val) ∧
      (∀ i, ∃ x : Word D N, score (t none) x.val < score (t (some i)) x.val ∧
          ∀ j, j ≠ i → score (t (some j)) x.val < score (t none) x.val) ∧
      (∀ q, cost q = N+1 → (∀ i, 0 < total (g i) q) →
          ∀ i, score (t (some i)) q < score (t none) q) ∧
      (∀ m, N < m → ∀ A, closedBy t m A = A) ∧ ∀ m, anti t m := by
  sorry

end Graviterra.Scores

end
namespace Graviterra.Tables
structure Pt where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq

def dot (u x : Pt) :=
  u.a*x.a + u.b*x.b + u.c*x.c + u.d*x.d + u.e*x.e + u.f*x.f

def one : Pt := ⟨1,1,1,1,1,1⟩
def zero : Pt := ⟨0,0,0,0,0,0⟩
def size (x : Pt) : ℕ := dot one x

structure Reading where
  word : Pt
  root : ℕ
  best : ℕ

structure Table where
  mask : Pt
  budget : ℕ
  root : Pt
  pairs : List (Pt × Pt)
  marks : List Reading

def fiftyNine : Table :=
  ⟨⟨0,0,0,0,0,0⟩,10,⟨177,22,22,22,22,91⟩,
    [(⟨186,18,18,18,22,36⟩,⟨2,1,1,2,2,0⟩),
     (⟨191,25,25,11,14,0⟩,⟨1,1,1,1,1,0⟩),
     (⟨179,26,26,17,16,70⟩,⟨1,2,2,1,2,0⟩),
     (⟨176,20,20,14,28,87⟩,⟨1,2,2,1,3,0⟩),
     (⟨182,17,17,12,30,52⟩,⟨1,1,1,1,2,0⟩),
     (⟨180,15,27,17,22,67⟩,⟨1,1,2,1,2,0⟩),
     (⟨176,22,24,18,22,89⟩,⟨1,2,3,1,3,0⟩),
     (⟨176,24,22,18,22,89⟩,⟨1,3,2,1,3,0⟩),
     (⟨180,27,15,17,22,67⟩,⟨1,2,1,1,2,0⟩),
     (⟨181,22,17,18,24,64⟩,⟨2,2,1,2,3,0⟩),
     (⟨183,19,24,18,20,52⟩,⟨2,1,2,2,2,0⟩),
     (⟨181,17,22,18,24,64⟩,⟨2,1,2,2,3,0⟩),
     (⟨183,24,19,18,20,52⟩,⟨2,2,1,2,2,0⟩),
     (⟨0,0,0,155,0,733⟩,⟨1,1,1,2,2,0⟩),
     (⟨98,0,0,81,24,363⟩,⟨1,1,1,2,3,0⟩),
     (⟨26,0,24,129,0,651⟩,⟨1,1,2,2,2,0⟩),
     (⟨124,0,24,55,24,281⟩,⟨1,1,2,2,3,0⟩),
     (⟨26,24,0,129,0,651⟩,⟨1,2,1,2,2,0⟩),
     (⟨124,24,0,55,24,281⟩,⟨1,2,1,2,3,0⟩),
     (⟨52,24,24,103,0,569⟩,⟨1,2,2,2,2,0⟩),
     (⟨150,24,24,29,24,199⟩,⟨1,2,2,2,3,0⟩),
     (⟨50,0,0,129,0,531⟩,⟨2,1,1,3,1,0⟩),
     (⟨148,0,0,55,24,161⟩,⟨2,1,1,3,2,0⟩),
     (⟨76,0,24,103,0,449⟩,⟨2,1,2,3,1,0⟩),
     (⟨174,0,24,29,24,79⟩,⟨2,1,2,3,2,0⟩),
     (⟨76,24,0,103,0,449⟩,⟨2,2,1,3,1,0⟩),
     (⟨174,24,0,29,24,79⟩,⟨2,2,1,3,2,0⟩),
     (⟨102,24,24,77,0,367⟩,⟨2,2,2,3,1,0⟩),
     (⟨155,0,0,0,0,202⟩,⟨5,0,0,0,0,1⟩),
     (⟨155,0,0,0,24,200⟩,⟨5,0,0,0,1,1⟩),
     (⟨155,0,0,24,0,200⟩,⟨5,0,0,1,0,1⟩),
     (⟨155,0,0,24,24,198⟩,⟨5,0,0,1,1,1⟩),
     (⟨155,0,24,0,0,200⟩,⟨5,0,1,0,0,1⟩),
     (⟨155,0,24,0,24,198⟩,⟨5,0,1,0,1,1⟩),
     (⟨155,0,24,24,0,198⟩,⟨5,0,1,1,0,1⟩),
     (⟨155,0,24,24,24,196⟩,⟨5,0,1,1,1,1⟩),
     (⟨155,24,0,0,0,200⟩,⟨5,1,0,0,0,1⟩),
     (⟨155,24,0,0,24,198⟩,⟨5,1,0,0,1,1⟩),
     (⟨155,24,0,24,0,198⟩,⟨5,1,0,1,0,1⟩),
     (⟨155,24,0,24,24,196⟩,⟨5,1,0,1,1,1⟩),
     (⟨155,24,24,0,0,198⟩,⟨5,1,1,0,0,1⟩),
     (⟨155,24,24,0,24,196⟩,⟨5,1,1,0,1,1⟩),
     (⟨155,24,24,24,0,196⟩,⟨5,1,1,1,0,1⟩),
     (⟨155,24,24,24,24,194⟩,⟨5,1,1,1,1,1⟩),
     (⟨179,0,0,0,0,80⟩,⟨6,0,0,0,0,1⟩),
     (⟨179,0,0,0,24,78⟩,⟨6,0,0,0,1,1⟩),
     (⟨179,0,0,24,0,78⟩,⟨6,0,0,1,0,1⟩),
     (⟨179,0,0,24,24,76⟩,⟨6,0,0,1,1,1⟩),
     (⟨179,0,24,0,0,78⟩,⟨6,0,1,0,0,1⟩),
     (⟨179,0,24,0,24,76⟩,⟨6,0,1,0,1,1⟩),
     (⟨179,0,24,24,0,76⟩,⟨6,0,1,1,0,1⟩),
     (⟨179,0,24,24,24,74⟩,⟨6,0,1,1,1,1⟩),
     (⟨179,24,0,0,0,78⟩,⟨6,1,0,0,0,1⟩),
     (⟨179,24,0,0,24,76⟩,⟨6,1,0,0,1,1⟩),
     (⟨179,24,0,24,0,76⟩,⟨6,1,0,1,0,1⟩),
     (⟨179,24,0,24,24,74⟩,⟨6,1,0,1,1,1⟩),
     (⟨179,24,24,0,0,76⟩,⟨6,1,1,0,0,1⟩),
     (⟨179,24,24,0,24,74⟩,⟨6,1,1,0,1,1⟩),
     (⟨179,24,24,24,0,74⟩,⟨6,1,1,1,0,1⟩)],
    [⟨⟨2,2,2,2,3,0⟩,552,548⟩,
     ⟨⟨2,2,2,3,2,0⟩,552,546⟩,
     ⟨⟨6,1,1,1,1,1⟩,1241,1231⟩]⟩


noncomputable def coordinates (x : Pt) : Fin 6 → ℝ :=
  ![x.a,x.b,x.c,x.d,x.e,x.f]

theorem three_marks :
    ∃ u v w, fiftyNine.marks.map Reading.word = [u,v,w] ∧
      LinearIndependent ℝ (![coordinates u,coordinates v,coordinates w] : Fin 3 → Fin 6 → ℝ) := by
  sorry

end Graviterra.Tables

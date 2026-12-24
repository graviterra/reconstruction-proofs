module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.GCD.Basic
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

theorem natural (g : I → D → ℝ) (N : ℕ) :
    ∃ (r : D → ℕ) (s : I → D → ℕ), ∀ i, ∀ w : Word D N,
      (0 < total (g i) w.val → score (s i) w.val < score r w.val) ∧
      (total (g i) w.val ≤ 0 → score r w.val < score (s i) w.val) := by
  sorry

theorem realize (g : I → D → ℝ) (premise : Premise N g) :
    ∃ (r : D → ℕ) (s : I → D → ℕ),
      (∀ w : Word D N, ∃ i, score r w.val < score (s i) w.val) ∧
      (∀ i, ∃ w : Word D N, score r w.val < score (s i) w.val ∧
        ∀ j, j ≠ i → score (s j) w.val < score r w.val) ∧
      (∀ q : D → ℕ, cost q = N+1 → (∀ i, 0 < total (g i) q) →
        ∀ i, score (s i) q < score r q) := by
  sorry

theorem permanent (g : I → D → ℝ) [Nonempty I] :
    (∀ w : D → ℕ, 0 < cost w → ∃ i, total (g i) w ≤ 0) ↔
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      ∀ j, ∑ i, t i * g i j ≤ 0 := by
  sorry

theorem domination (r : D → ℝ) (s : I → D → ℝ) [Nonempty I] :
    (∀ w : D → ℕ, 0 < cost w → ∃ i, total r w ≤ total (s i) w) ↔
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      ∀ j, r j ≤ ∑ i, t i * s i j := by
  sorry

theorem stabilize (s : I → D → ℝ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ (i : I) (A : Finset I),
      (∀ x : Word D m, ∃ j ∈ A, total (s i) x.val ≤ total (s j) x.val) ↔
      ∀ x : D → ℕ, 0 < cost x → ∃ j ∈ A, total (s i) x ≤ total (s j) x := by
  sorry

end Graviterra.Scores
end

/-!
# Graviterra · Primitive first wins and the exact stabilization budget
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

@[expose] public section
noncomputable section
namespace Graviterra.Scores.Binary
open Replication.FiniteBudget
open scoped Classical

def bid (r : Fin 2 → ℕ) (x y : ℕ) := x * r 0 + y * r 1

def Wins {I : Type} (r : Fin 2 → ℕ) (s : I → Fin 2 → ℕ) (x y : ℕ) :=
  0 < x + y ∧ ∀ i, bid (s i) x y < bid r x y

def First {I : Type} (r : Fin 2 → ℕ) (s : I → Fin 2 → ℕ) (x y : ℕ) :=
  Wins r s x y ∧ ∀ u v, Wins r s u v → x+y ≤ u+v

def Box (U V : ℕ) (r : Fin 2 → ℕ) := r 0 ≤ U ∧ r 1 ≤ V

def Stable (U V N : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (s : I → Fin 2 → ℕ), (∀ i, Box U V (s i)) →
    ∀ m ≥ N, ∀ (i : I) (A : Finset I),
      (∀ x : Word (Fin 2) m, ∃ j ∈ A, score (s i) x.val ≤ score (s j) x.val) ↔
      ∀ x : Fin 2 → ℕ, 0 < cost x → ∃ j ∈ A, score (s i) x ≤ score (s j) x

variable {I : Type} {r : Fin 2 → ℕ} {s : I → Fin 2 → ℕ}
  {x y U V N a b c d : ℕ}

theorem primitive (h : First r s x y) : Nat.Coprime x y := by
  sorry

theorem certificate (h : First r s x y) (hx : 0 < x) (hy : 0 < y) :
    ∃ (a b c d : ℕ) (i j : I), x = b+d ∧ y = a+c ∧ a*d = b*c+1 ∧ i ≠ j ∧
      s i 0 + a ≤ r 0 ∧ r 1 + b ≤ s i 1 ∧ s j 1 + d ≤ r 1 ∧ r 0 + c ≤ s j 0 ∧
      ∀ u v, bid (s i) u v < bid r u v → bid (s j) u v < bid r u v → x ≤ u ∧ y ≤ v := by
  sorry

theorem mixed_bounds (h : First r s x y) (hx : 0 < x) (hy : 0 < y)
    (cap : ∀ i, Box U V (s i)) : x ≤ V ∧ y ≤ U := by
  sorry

theorem least_counts (h : First r s x y) (hx : 0 < x) (hy : 0 < y)
    {u v : ℕ} (w : Wins r s u v) : x ≤ u ∧ y ≤ v := by
  sorry

theorem forced_corners (h : First r s V U) (hU : 0 < U) (hV : 0 < V)
    (cap : ∀ i, Box U V (s i)) :
    V.Coprime U ∧ V * r 0 + U * r 1 = U * V + 1 ∧
      ∃ i j : I, i ≠ j ∧ s i = ![0,V] ∧ s j = ![U,0] := by
  sorry

theorem axial_model (hx : 0 < x) (hy : 0 < y) (cop : x.Coprime y) :
    ∃ r : Fin 2 → ℕ, Box y x r ∧
      First r ![![0,x],![y,0]] x y ∧ x * r 0 + y * r 1 = x*y+1 := by
  sorry

theorem spectrum (hx : 0 < x) (hy : 0 < y) :
    (∃ (r : Fin 2 → ℕ) (s : Fin 2 → Fin 2 → ℕ),
        Box U V r ∧ (∀ i, Box U V (s i)) ∧ First r s x y) ↔
    x.Coprime y ∧ x ≤ V ∧ y ≤ U := by
  sorry

theorem stable_iff :
    Stable U V N ↔
    1 ≤ N ∧ ∀ x y : ℕ, 0 < x → 0 < y → x ≤ V → y ≤ U → x.Coprime y → x+y ≤ N := by
  sorry

theorem square {H : ℕ} (h : 2 ≤ H) : Stable H H N ↔ 2*H-1 ≤ N := by
  sorry

theorem coprime_box (hu : 0 < U) (hv : 0 < V) (cop : U.Coprime V) :
    Stable U V N ↔ U+V ≤ N := by
  sorry

theorem finite_domination {H : ℕ} (hH : 2 ≤ H) (hN : 2*H-1 ≤ N)
    [Fintype I] (S : I → Fin 2 → ℕ) (cap : ∀ i, Box H H (S i))
    (i : I) (A : Finset I) (ha : A.Nonempty) :
    (∀ w : Word (Fin 2) N, ∃ j ∈ A, score (S i) w.val ≤ score (S j) w.val) ↔
    ∃ t : A → ℝ, (∀ j, 0 ≤ t j) ∧ ∑ j, t j = 1 ∧
      ∀ k, (S i k : ℝ) ≤ ∑ j, t j * S j k := by
  sorry

end Graviterra.Scores.Binary
end

/-!
# Graviterra · Sharp two-probe score range for simultaneous finite realization
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

@[expose] public section
noncomputable section
namespace Graviterra.Scores.Binary
open Replication.FiniteBudget Finset
open scoped Classical

def radius (N : ℕ) := max N (2*N-3)

def Matches {I : Type} (g : I → Fin 2 → ℝ) (N H : ℕ) : Prop :=
  ∃ (r : Fin 2 → ℕ) (s : I → Fin 2 → ℕ), Box H H r ∧ (∀ i, Box H H (s i)) ∧
    ∀ i, ∀ w : Word (Fin 2) N,
      (0 < total (g i) w.val → score (s i) w.val < score r w.val) ∧
      (total (g i) w.val ≤ 0 → score r w.val < score (s i) w.val)

def Palette (N H : ℕ) := ∀ (I : Type) [Fintype I] (g : I → Fin 2 → ℝ), Matches g N H

variable {N H : ℕ}

theorem shared_root {I : Type} (g : I → Fin 2 → ℝ) (N : ℕ) :
    ∃ s : I → Fin 2 → ℕ, (∀ i, Box (2*radius N) (2*radius N) (s i)) ∧
      ∀ i, ∀ w : Word (Fin 2) N,
        (0 < total (g i) w.val → score (s i) w.val < score ![radius N,radius N] w.val) ∧
        (total (g i) w.val ≤ 0 → score ![radius N,radius N] w.val < score (s i) w.val) := by
  sorry

theorem sharp_palette (N : ℕ) :
    ∃ g : Fin 2 → Fin 2 → ℝ,
      (∀ i, ∀ w : Word (Fin 2) N, total (g i) w.val ≠ 0) ∧
      ∀ H, Matches g N H ↔ 2*radius N ≤ H := by
  sorry

theorem palette_iff : Palette N H ↔ 2*max N (2*N-3) ≤ H := by
  sorry

end Graviterra.Scores.Binary
end

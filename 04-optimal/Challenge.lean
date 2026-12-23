module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions
/-!
# Graviterra · The sharp best measurement counts
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def high (A : I → D → ℝ) (i : I) (p : D → ℕ) :=
  ∀ k, k ≠ i → eval (A k) p < eval (A i) p
end Graviterra.Capacity
end
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {D : Type} [Fintype D]

def vector (p : D → ℕ) (j : D) := (p j : ℝ)

def dim (U : Set (D → ℕ)) : ℕ := finrank ℝ (Submodule.span ℝ (vector '' U))

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {I D : Type} [Fintype I] [Fintype D]

def same {J : Type} (B : J → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  (∀ j, eval (B j) w ≤ H w) ∧ ∃ j, eval (B j) w = H w

def Determines (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ w ∈ E, same B H w) → ∃ e : I ≃ J, ∀ i, B (e i) = A i

def Forces (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ),
    (∀ w ∈ E, same B H w) → ∀ i, ∃ j, B j = A i

def shared (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  ∃ i j, i ≠ j ∧ eval (A i) w = H w ∧ eval (A j) w = H w

def active (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (U : Finset (D → ℕ)) (i : I) :=
  {w | w ∈ U ∧ eval (A i) w = H w}

end Graviterra.Ties
end
namespace Graviterra.Cyclic

def F (d p : ℕ) : ℕ :=
  let j := d / 2
  if d % 2 = 0 then (p-j).choose j + (p-j-1).choose (j-1)
  else 2 * (p-j-1).choose j

noncomputable def threshold (d k : ℕ) : ℕ := sInf {p | d ≤ p ∧ k+1 ≤ F d p}

end Graviterra.Cyclic
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity Filter
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
  {A : I → D → ℝ} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 1000000

def positions (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (S : Finset I) (E : Finset (D → ℕ)) :=
  ∀ i ∈ S, A i ∈ ({x : D → ℝ | ∀ w ∈ E, eval x w ≤ H w} : Set _).extremePoints ℝ

end Graviterra.Ties
end
noncomputable section
namespace Graviterra.Ties
open Finset Module Graviterra.Cyclic Graviterra.Capacity
open scoped Classical
variable {K I D : Type} [Fintype K] [Fintype I] [Fintype D]
theorem triangle_rank
    (U : (K → ℝ) →ₗ[ℝ] (D → ℝ)) (surj : Function.Surjective U)
    (c : D → ℝ) (q : I → ℝ) (inj : Function.Injective q) (m : ℕ)
    (y : I → K → ℝ) (fiber : ∀ i, U (y i) = c) (R : I → Finset K)
    (bound : ∀ i, (R i).card ≤ m) (nz : ∀ i, ∀ r ∈ R i, y i r ≠ 0)
    (zero : ∀ i j, q j < q i → ∃ r ∈ R i, y j r = 0) :
    Fintype.card I ≤ (Fintype.card K - Fintype.card D + m).choose m := by
  sorry

theorem triangle_extra
    (U : (K → ℝ) →ₗ[ℝ] (D → ℝ)) (surj : Function.Surjective U)
    (c : D → ℝ) (q : I → ℝ) (inj : Function.Injective q) (m : ℕ)
    (y : I → K → ℝ) (fiber : ∀ i, U (y i) = c) (R : I → Finset K)
    (bound : ∀ i, (R i).card ≤ m) (nz : ∀ i, ∀ r ∈ R i, y i r ≠ 0)
    (zero : ∀ i j, q j < q i → ∃ r ∈ R i, y j r = 0)
    (z : K → ℝ) (fz : U z = c) (extra : ∀ i, ∃ r ∈ R i, z r = 0) :
    Fintype.card I + 1 ≤ (Fintype.card K - Fintype.card D + m).choose m := by
  sorry

end Graviterra.Ties
namespace Graviterra.Ties
open Finset Module Graviterra.Cyclic Graviterra.Capacity
open scoped Classical
variable {I K : Type} [Fintype K]

def plus (v : K → ℝ) := univ.filter (fun k => 0 < v k)
def minus (v : K → ℝ) := univ.filter (fun k => v k < 0)

theorem triangular (extra : Bool) (A : I → K → ℝ) (b : K → ℝ) (v : I → K → ℝ)
    (q : I → ℝ) (Z z : K → ℝ) (qz : ℝ)
    (below : ∀ i k, A i k ≤ b k) (above : extra = true → ∀ k, b k ≤ Z k)
    (active : ∀ i k, v i k ≠ 0 → A i k = b k)
    (rev : extra = true → ∀ k, z k ≠ 0 → Z k = b k)
    (obj : ∀ i j, q j = ∑ k, v i k * A j k)
    (objz : ∀ i, qz = ∑ k, v i k * Z k) (big : extra = true → ∀ i, q i < qz) :
    (∀ i j, q j < q i → ∃ k ∈ plus (v i), v j k = 0) ∧
    (∀ i j, q i < q j → ∃ k ∈ minus (v i), v j k = 0) ∧
    (extra = true → ∀ i, ∃ k ∈ plus (v i), z k = 0) := by
  sorry

theorem binomial_split (d p : ℕ) (hd : 2 ≤ d) (hp : d ≤ p) :
    (p-d+d/2).choose (d/2) + (p-d+(d-d/2-1)).choose (d-d/2-1) = F d p := by
  sorry

end Graviterra.Ties
namespace Graviterra.Ties
open Finset Module Graviterra.Cyclic Graviterra.Capacity
open scoped Classical
variable {K I D : Type} [Fintype K] [Fintype I] [Fintype D]
theorem split_count (extra : Bool) (d : ℕ) (hd : 2 ≤ d) (hp : d ≤ Fintype.card K)
    (v : I → K → ℝ) (cost : ∀ i, (univ.filter (fun k => v i k ≠ 0)).card ≤ d)
    (upper : ∀ S : Finset I, (∀ i ∈ S, (plus (v i)).card ≤ d/2) →
      S.card + extra.toNat ≤ (Fintype.card K - d + d/2).choose (d/2))
    (lower : ∀ S : Finset I, (∀ i ∈ S, (minus (v i)).card ≤ d-d/2-1) →
      S.card ≤ (Fintype.card K - d + (d-d/2-1)).choose (d-d/2-1)) :
    Fintype.card I + extra.toNat ≤ F d (Fintype.card K) := by
  sorry

theorem fiber_count (extra : Bool) (hd : 2 ≤ Fintype.card D)
    (L : (K → ℝ) →ₗ[ℝ] (D → ℝ)) (surj : Function.Surjective L)
    (c : D → ℝ) (q : I → ℝ) (inj : Function.Injective q)
    (v : I → K → ℝ) (fiber : ∀ i, L (v i) = c)
    (cost : ∀ i, (univ.filter (fun k => v i k ≠ 0)).card ≤ Fintype.card D)
    (z : K → ℝ) (fz : extra = true → L z = c)
    (hp : ∀ i j, q j < q i → ∃ k ∈ plus (v i), v j k = 0)
    (hn : ∀ i j, q i < q j → ∃ k ∈ minus (v i), v j k = 0)
    (hz : extra = true → ∀ i, ∃ k ∈ plus (v i), z k = 0) :
    Fintype.card I + extra.toNat ≤ F (Fintype.card D) (Fintype.card K) := by
  sorry

end Graviterra.Ties
namespace Graviterra.Ties
open Finset Module Graviterra.Cyclic Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D]
theorem vertex_full (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : V.Nonempty) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    ∀ u : D → ℝ, (∀ w ∈ Q, eval u w = 0) → u = 0 := by
  sorry

theorem anti_vertex (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ))
    (full : ∀ u : D → ℝ, (∀ w ∈ Q, eval u w = 0) → u = 0) :
    ∃ z : D → ℝ, (∀ w ∈ Q, w ≠ 0 → G w ≤ eval z w) ∧
      ∀ u : D → ℝ, (∀ w ∈ Q, w ≠ 0 → eval z w = G w → eval u w = 0) → u = 0 := by
  sorry

theorem positive_weights (Q : Finset (D → ℕ)) (V : Finset (D → ℝ)) :
    ∃ p : (D → ℕ) → ℝ, (∀ w, 0 < p w) ∧
      ∀ x ∈ V, ∀ y ∈ V, (∑ w ∈ Q, p w * eval x w) = ∑ w ∈ Q, p w * eval y w →
        ∀ w ∈ Q, eval x w = eval y w := by
  sorry

theorem anti_positive (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : 2 ≤ V.card) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    ∃ (c z : D → ℝ) (p : (D → ℕ) → ℝ), (∀ w, 0 < p w) ∧
      (∀ j, c j = ∑ w ∈ Q, p w * vector w j) ∧
      Function.Injective (fun x : ↥V => ∑ j, c j * x.val j) ∧
      (∀ x ∈ V, (∑ j, c j * x j) < ∑ j, c j * z j) ∧
      (∀ w ∈ Q, w ≠ 0 → G w ≤ eval z w) ∧
      (∀ u : D → ℝ, (∀ w ∈ Q, w ≠ 0 → eval z w = G w → eval u w = 0) → u = 0) ∧
      dim {w | w ∈ Q ∧ eval z w = G w} = Fintype.card D := by
  sorry

end Graviterra.Ties
namespace Graviterra.Ties
open Finset Module Graviterra.Cyclic Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
omit [Nontrivial D] in
theorem sparse_rank_coefficients (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (x c : D → ℝ)
    (hx : ∀ u : D → ℝ, (∀ w ∈ Q, w ≠ 0 → eval x w = G w → eval u w = 0) → u = 0) :
    ∃ y : ↥Q → ℝ, (∑ w : Q, y w • vector w.val) = c ∧ (Finset.univ.filter (fun w => y w ≠ 0)).card ≤ Fintype.card D ∧
      ∀ w, y w ≠ 0 → w.val ≠ 0 ∧ eval x w.val = G w.val := by
  sorry

omit [Nontrivial D] in
theorem sparse_coefficients (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (x c : D → ℝ)
    (hx : x ∈ ({y : D → ℝ | ∀ w ∈ Q, eval y w ≤ G w} : Set _).extremePoints ℝ) :
    ∃ y : ↥Q → ℝ, (∑ w : Q, y w • vector w.val) = c ∧ (Finset.univ.filter (fun w => y w ≠ 0)).card ≤ Fintype.card D ∧
      ∀ w, y w ≠ 0 → eval x w.val = G w.val := by
  sorry

theorem word_bound (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)) (V : Finset (D → ℝ))
    (ne : 2 ≤ V.card) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w ∈ Q, eval x w ≤ G w} : Set _).extremePoints ℝ) :
    V.card+1 ≤ F (Fintype.card D) Q.card := by
  sorry

variable {I : Type} [Fintype I] [Nonempty I]
theorem exact_minima :
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Forces A H E ∧ E.card = n}
      (Fintype.card I + threshold (Fintype.card D) (Fintype.card I)) ∧
    IsLeast {n | ∃ A : I → D → ℝ, ∃ H E, (∀ p, same A H p) ∧
      (∀ i, ∃ p, high A i p) ∧ Determines A H E ∧ E.card = n}
      (min (Fintype.card I * Fintype.card D) (Fintype.card I + threshold (Fintype.card D) (Fintype.card I))) := by
  sorry

end Graviterra.Ties
end

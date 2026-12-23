module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Graviterra · One more rank under independent composition.
Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/

open Finset
namespace Graviterra.Extension

@[expose] public def Layer (T : ℤ) (n m r k : ℕ) : Prop :=
  ∃ (I A W : Type) (_i : Fintype I) (_a : Fintype A) (_w : Fintype W),
  ∃ (s l : I) (g : A → (I → ℤ) →ₗ[ℤ] ℤ) (v : A → I → ℤ) (q : W → I → ℤ),
    Fintype.card I = n ∧ Fintype.card A = m ∧ Fintype.card W = r ∧
    s ≠ l ∧
    (∀ a i, 0 < v a i) ∧ (∀ w i, 0 < q w i) ∧
    (∀ a, (k:ℤ) * v a s < v a l) ∧ (∀ w, (k:ℤ) * q w s < q w l) ∧
    (∀ a, (∑ i, v a i) < T) ∧ (∀ w, (∑ i, q w i) = T) ∧
    (∀ a, g a (v a) = 0) ∧ (∀ a b, a ≠ b → 0 < g a (v b)) ∧
    (∀ a w, 0 < g a (q w)) ∧
    (∀ p : I → ℤ, (∑ i, p i) ≤ T → (∀ a, 0 < g a p) → ∃ w, p = q w) ∧
    LinearIndependent ℝ (fun w i => (q w i : ℝ))

@[expose] public def Realized (T : ℤ) (n m r : ℕ) : Prop :=
  ∃ (I A W : Type) (_i : Fintype I) (_a : Fintype A) (_w : Fintype W),
  ∃ (c : Option A → I → ℕ) (q : W → I → ℤ),
    let score := fun (a : Option A) (p : I → ℤ) => ∑ i, (c a i : ℤ) * p i
    let word := fun (N : ℤ) (p : I → ℤ) =>
      (∀ i, 0 ≤ p i) ∧ 0 < (∑ i, p i) ∧ (∑ i, p i) ≤ N
    let cl := fun (N : ℤ) (S : Set (Option A)) =>
      {a | ∀ p, word N p → ∃ b ∈ S, score a p ≤ score b p}
    Fintype.card I = n ∧ Fintype.card A = m ∧ Fintype.card W = r ∧
    (∀ w, (∀ i, 0 < q w i) ∧ (∑ i, q w i) = T) ∧
    LinearIndependent ℝ (fun w i => (q w i : ℝ)) ∧
    (∀ p, word T p → ((∀ a, score (some a) p < score none p) ↔ ∃ w, p = q w)) ∧
    (∀ p, word T p → Function.Injective (fun a => score a p)) ∧
    (∀ S a, a ∈ cl (T-1) S ↔ a ∈ S ∨ (a = none ∧ ∀ i, some i ∈ S)) ∧
    (∀ N, T ≤ N → ∀ S, cl N S = S) ∧
    ∀ N, 0 < N →
      cl N ∅ = ∅ ∧ (∀ S, S ⊆ cl N S) ∧ Monotone (cl N) ∧
      (∀ S, cl N (cl N S) = cl N S) ∧
      ∀ S a b, a ∉ cl N S → b ∉ cl N S →
        a ∈ cl N (insert b S) → b ∈ cl N (insert a S) → a = b

public theorem one_more {T : ℤ} {n m r k : ℕ}
    (time : 2*((n:ℤ) + k + 1) < T) (hr : 0 < r)
    (seed : Layer T n m r (k+1)) :
    Layer T (n+1) (m+(2^n-1)) (r+1) k := by
  sorry

public theorem raise_many {T : ℤ} {n m r k : ℕ}
    (time : 2*((n:ℤ) + k) < T) (hr : 0 < r)
    (full : m + 1 + r = 2^n) (seed : Layer T n m r k) :
    Layer T (n+k) (2^(n+k)-1-(r+k)) (r+k) 0 := by
  sorry

public theorem four_starts {T : ℤ} {d : ℕ} (dim : 4 ≤ d)
    (time : 9*(d:ℤ)+21 ≤ T)
    (one : ∀ n, 4 ≤ n → n ≤ d → Layer T n (2^n-2) 1 (d-n))
    (two : Layer T 4 13 2 (d-4))
    (three : Layer T 3 5 2 (d-3))
    (all : Layer T 3 4 3 (d-3))
    (r : ℕ) (low : 1 ≤ r) (high : r ≤ d) :
    Layer T d (2^d-1-r) r 0 := by
  sorry

public theorem realize {T : ℤ} {n m r k : ℕ} (time : 1 < T) (hr : 0 < r)
    (seed : Layer T n m r k) : Realized T n m r := by
  sorry

public theorem all_ranks {T : ℤ} {d : ℕ} (dim : 4 ≤ d)
    (time : 9*(d:ℤ)+21 ≤ T)
    (one : ∀ n, 4 ≤ n → n ≤ d → Layer T n (2^n-2) 1 (d-n))
    (two : Layer T 4 13 2 (d-4))
    (three : Layer T 3 5 2 (d-3))
    (all : Layer T 3 4 3 (d-3))
    (r : ℕ) (low : 1 ≤ r) (high : r ≤ d) :
    Realized T d (2^d-1-r) r := by
  sorry

public theorem seed_four (T : ℤ) (k : ℕ) (time : 9*((4:ℤ)+k)+21 ≤ T) :
    Layer T 4 14 1 k := by
  sorry

public theorem fourteen_offsets (a b c : ℕ) :
    Realized (30 + 11*(a:ℤ) + 7*b + 3*c) 4 14 1 := by
  sorry

public theorem seed_two (T : ℤ) (k : ℕ) (time : 9*((4:ℤ)+k)+21 ≤ T) :
    Layer T 4 13 2 k := by
  sorry

public theorem rank_two (k : ℕ) (T : ℤ) (time : 9*(3+(k:ℤ))+21 ≤ T) :
    Layer T 3 5 2 k := by
  sorry

public theorem rank_three (k : ℕ) (T : ℤ) (time : 9*(3+(k:ℤ))+21 ≤ T) :
    Layer T 3 4 3 k := by
  sorry


end Graviterra.Extension
namespace Graviterra.Ceiling
open Graviterra.Extension
public abbrev Head := Fin 5 → ℤ
public abbrev Pt (J : Type) := Head × (J → ℤ)
variable {J : Type}
@[expose] public def Hull (A : Set (Pt J)) (x : Pt J) :=
  ∀ f : Pt J →ₗ[ℤ] ℤ, ∀ b : ℤ, (∀ y ∈ A, b ≤ f y) → b ≤ f x

public theorem dyadic [Fintype J] (A : Set (Pt J)) (finite : A.Finite)
    (strict : Pt J → Prop) (endpt : Pt J)
    (step : ∀ x, strict x → ∃ p ∈ A, ∃ y, strict y ∧ y + y = x + p)
    (finish : ∀ x, strict x → Hull A x → x = endpt)
    (x : Pt J) (hx : strict x) :
    ∃ n : ℕ, ∃ t : ℕ → Pt J, (∀ i < n, t i ∈ A) ∧
      x = endpt + ∑ i ∈ range n, (2:ℤ)^i • (endpt - t i) := by
  sorry

public theorem configurations (J : Type) [Fintype J] :
    ∃ (A : Set (Pt J)) (w : Pt J),
      A.Finite ∧ 0 ∈ A ∧ w ∈ A ∧ w ≠ 0 ∧
      Nat.card {x : Pt J // x ∈ A ∧ x ≠ 0 ∧ x ≠ w} = 2^(5+Fintype.card J)-2 ∧
      (∀ x : Pt J, ∃ p ∈ A, ∃ y : Pt J, y+y = x+p) ∧
      (∀ x, Hull A x → x ∈ A) ∧
      (∀ x ∈ A, x ≠ 0 → x ≠ w → ∃ f : Pt J →ₗ[ℤ] ℤ, f x = 0 ∧
        ∀ z ∈ A, z ≠ 0 → z ≠ x → 0 < f z) := by
  sorry

public theorem maximal_offsets (n a b c : ℕ) (dim : 5 ≤ n) :
    Realized (9*(n:ℤ) + 12 + 11*a + 7*b + 3*c) n (2^n-2) 1 := by
  sorry

public theorem eventual (n : ℕ) (T : ℤ) (dim : 4 ≤ n) (time : 9*(n:ℤ)+21 ≤ T) :
    Realized T n (2^n-2) 1 := by
  sorry

public theorem ceiling_upper (d r N : ℕ) {I J : Type} [Fintype I] [Fintype J]
    (dim : Fintype.card J = d) (v : I → J → ℝ) :
    let cost (w : J → ℕ) := ∑ j, w j
    let gain (i : I) (w : J → ℕ) := ∑ j, (w j : ℝ) * v i j
    let next : Set (J → ℝ) :=
      {x | ∃ w : J → ℕ, cost w = N+1 ∧ (∀ i, 0 < gain i w) ∧
        x = fun j => (w j : ℝ)}
    (∀ w : J → ℕ, 0 < cost w → cost w ≤ N → ¬ ∀ i, 0 < gain i w) →
    (∀ i, ∃ w : J → ℕ, 0 < cost w ∧ cost w ≤ N ∧ ∀ k, k ≠ i → 0 < gain k w) →
    r ≤ Module.finrank ℝ (Submodule.span ℝ next) → Fintype.card I ≤ 2^d-1-r := by
  sorry

public theorem sharp_rank (d r N : ℕ) (dim : 4 ≤ d) (time : 9*d+20 ≤ N) (low : 1 ≤ r) (high : r ≤ d) :
    Realized (↑N+1) d (2^d-1-r) r ∧
    ∀ {I J : Type} [Fintype I] [Fintype J], Fintype.card J = d → ∀ v : I → J → ℝ,
    let cost (w : J → ℕ) := ∑ j, w j
    let gain (i : I) (w : J → ℕ) := ∑ j, (w j : ℝ) * v i j
    let next : Set (J → ℝ) :=
      {x | ∃ w : J → ℕ, cost w = N+1 ∧ (∀ i, 0 < gain i w) ∧
        x = fun j => (w j : ℝ)}
    (∀ w : J → ℕ, 0 < cost w → cost w ≤ N → ¬ ∀ i, 0 < gain i w) →
    (∀ i, ∃ w : J → ℕ, 0 < cost w ∧ cost w ≤ N ∧ ∀ k, k ≠ i → 0 < gain k w) →
    r ≤ Module.finrank ℝ (Submodule.span ℝ next) → Fintype.card I ≤ 2^d-1-r := by
  sorry

end Graviterra.Ceiling

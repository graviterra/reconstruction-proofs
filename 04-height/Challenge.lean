module
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Module.LinearMap.Basic

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Graviterra · Integral height in a four-dimensional simple frame

Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Height
open Finset
open scoped BigOperators
abbrev Point := Fin 4 → ℝ
def ht (x : Point) : ℝ := ∑ i, x i
def Box (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i < 1
def part (x : Point) : Point := fun i => Int.fract (x i)
def Integral (x : Point) : Prop := ∃ k : ℤ, ht x = k
def anchor (q z : Point) : Point := fun i => ht z * q i - z i

/-- The lattice contains integer vectors. Apart from its vertices,
the unit simplex has no lattice points. The finite set H lists the
canonical representatives of its integral-height classes. -/
structure Residues (L : AddSubgroup Point) (H : Finset Point) : Prop where
  integers : ∀ v : Fin 4 → ℤ, (fun i => (v i : ℝ)) ∈ L
  empty : ∀ u ∈ L, Box u → u ≠ 0 → 1 < ht u
  classes : ∀ u, u ∈ H ↔ u ∈ L ∧ Box u ∧ Integral u

/-- The four anchors are primitive and a lattice point in their cone
using two distinct rays lies coordinatewise above the top. -/
structure Frame (L : AddSubgroup Point) (H : Finset Point) (q : Point)
    : Prop extends Residues L H where
  top : q ∈ L
  large : ∀ i, 1 < q i
  primitive : ∀ z, Box z → anchor q z ∈ L →
    ∀ i, 0 < z i → ∃ j, j ≠ i ∧ 0 < z j
  mixed : ∀ z, (∀ i, 0 ≤ z i) → anchor q z ∈ L →
    ∀ i j, i ≠ j → 0 < z i → 0 < z j → ∀ k, q k ≤ anchor q z k

section
variable {L : AddSubgroup Point} {H : Finset Point} {q u v : Point}

def m (q : Point) := ht q - 1
def t (q : Point) (i : Fin 4) := q i / m q
def support (x : Point) : Finset (Fin 4) := univ.filter fun i => 0 < x i

def shift (q : Point) (n : ℤ) (u : Point) : Point := fun i => n * (2 * t q i) + u i
def carrySum (q : Point) (n : ℤ) (u : Point) : ℤ := ∑ i, ⌊shift q n u i⌋
def excess (q : Point) := ∑ i, ⌊2 * t q i⌋

/-- P lists all residue classes in the half-open unit cube. -/
def AllClasses (L : AddSubgroup Point) (P : Finset Point) :=
  ∀ x, x ∈ P ↔ x ∈ L ∧ Box x

/-- The sum of coordinates on L takes exactly the values in (1/b)ℤ. -/
def HeightImage (L : AddSubgroup Point) (b : ℕ) :=
  ∀ y : ℝ, (∃ x ∈ L, ht x = y) ↔ ∃ n : ℤ, y = (n:ℝ) / b

variable {P : Finset Point} {b : ℕ}


open scoped Classical
def unit (i : Fin 4) : Point := fun j => if j = i then 1 else 0
def vertices (C : Finset Point) (q : Point) : Finset Point := insert 0 (insert q C)
def Hull (A : Finset Point) (x : Point) :=
  ∀ f : Point →ₗ[ℝ] ℝ, ∀ b : ℝ, (∀ v ∈ A, b ≤ f v) → b ≤ f x

/-- Simple top in primitive edge coordinates. The four anchors and upper
orthant inequalities are the coordinate data of the four top edges.
Hull means the intersection of all closed supporting half-spaces. -/
structure Geometry (L : AddSubgroup Point) (P H C : Finset Point) (q : Point)
    (g : Point → Point →ₗ[ℝ] ℝ) : Prop where
  integers : ∀ v : Fin 4 → ℤ, (fun i => (v i : ℝ)) ∈ L
  all : AllClasses L P
  classes : ∀ u, u ∈ H ↔ u ∈ L ∧ Box u ∧ Integral u
  lattice : ∀ x ∈ vertices C q, x ∈ L
  upper : ∀ x ∈ vertices C q, ∀ i, x i ≤ q i
  axes : ∀ i, q - unit i ∈ C
  parity : ∀ x ∈ L, ∃ p ∈ vertices C q, ∃ y ∈ L, y + y = x + p
  empty : ∀ x ∈ L, Hull (vertices C q) x → x ∈ vertices C q
  exposed : ∀ v ∈ C, g v v = 0 ∧ 0 < g v q ∧ ∀ w ∈ C, w ≠ v → 0 < g v w


variable {C : Finset Point} {g : Point → Point →ₗ[ℝ] ℝ}
def Affordable (C : Finset Point) (w : Point) (N : ℕ) :=
  (∀ i, 1 ≤ w i) ∧ ∀ x ∈ C, ∑ i, w i * x i ≤ N

theorem balance (r : Residues L H) (hu : u ∈ H) (nz : u ≠ 0) :
    ht u = 2 ∧ ∀ i, 0 < u i := by
  sorry

theorem coordinate_injective (r : Residues L H) (i : Fin 4) :
    Set.InjOn (fun x : Point => x i) H := by
  sorry

theorem uniform (r : Residues L H) (i : Fin 4) (j : ℕ) (hj : j < H.card) :
    ∃! u ∈ H, u i = (j:ℝ) / H.card := by
  sorry

theorem cyclic (r : Residues L H) :
    ∃ g ∈ H, ∀ v ∈ H, ∃ k : ℕ, k < H.card ∧ v = part (k • g) := by
  sorry

theorem anchor_bounds (r : Frame L H q) (b : Box u) (a : anchor q u ∈ L)
    (nz : u ≠ 0) :
    (∀ i, q i ≤ anchor q u i) ∧
    1 + 1 / m q ≤ ht u ∧ ht u ≤ ((support u).card : ℝ) - 1 - 1 / m q := by
  sorry

theorem carries_two (r : Frame L H q) (hu : u ∈ H) (nz : u ≠ 0) :
    carrySum q 1 u = 2 := by
  sorry

theorem carry_identity (r : Frame L H q) :
    carrySum q (H.card:ℤ) 0 = 2 * ((H.card:ℤ) - 1) + excess q := by
  sorry

theorem height_bound (r : Frame L H q) :
    (excess q = 0 ∨ excess q = 1) ∧
    2 * (H.card:ℝ) + 1 ≤ (1 + (excess q:ℝ)) * m q := by
  sorry

theorem strict_bound (r : Frame L H q) : (H.card:ℝ) < m q := by
  sorry

theorem small_bound (r : Frame L H q) (small : ∀ i, q i < m q / 2) :
    (H.card:ℝ) ≤ (m q - 1) / 2 := by
  sorry

theorem index_formula (r : Residues L H) (all : AllClasses L P) (hb : 0 < b)
    (im : HeightImage L b) : P.card = b * H.card := by
  sorry

theorem integral_index (r : Frame L H q) (all : AllClasses L P)
    (integral : ∀ u ∈ L, Integral u) (bound : m q ≤ 29) :
    P.card = H.card ∧ (P.card:ℝ) < m q ∧ m q ≤ 29 := by
  sorry

theorem index_cap (q : Point) (p : ℕ) (large : ∀ i, 1 < q i) (budget : ht q ≤ 30)
    (det : p * (∏ i, q i) < 2 * (ht q - 1)^3) : p ≤ 1806 := by
  sorry

end

variable {L : AddSubgroup Point} {P H C : Finset Point} {q u v : Point}
  {g : Point → Point →ₗ[ℝ] ℝ}

theorem descend (r : Geometry L P H C q g) (hu : u ∈ L)
    (win : ∀ v ∈ C, 0 < g v u) (i : Fin 4) : q i ≤ u i := by
  sorry

theorem simplex (r : Geometry L P H C q g) (x : Point) (hx : x ∈ L)
    (b : Box x) (nz : x ≠ 0) : 1 < ht x := by
  sorry

theorem top_large (r : Geometry L P H C q g) (i : Fin 4) : 1 < q i := by
  sorry

theorem frame (r : Geometry L P H C q g) : Frame L H q := by
  sorry

theorem simple_bound (r : Geometry L P H C q g) :
    (∃ a ∈ H, ∀ v ∈ H, ∃ k : ℕ, k < H.card ∧ v = part (k • a)) ∧
    (excess q = 0 ∨ excess q = 1) ∧
    2 * (H.card:ℝ) + 1 ≤ (1 + (excess q:ℝ)) * m q ∧
    (H.card:ℝ) < m q ∧
    ((∀ i, q i < m q / 2) → (H.card:ℝ) ≤ (m q - 1) / 2) := by
  sorry

theorem cost_bound (r : Geometry L P H C q g) {w : Point} {N : ℕ}
    (cost : Affordable C w N) : m q ≤ N := by
  sorry

theorem simple_index (r : Geometry L P H C q g) {w : Point} {N : ℕ}
    (cost : Affordable C w N) (budget : N ≤ 29)
    (det : P.card * (∏ i, q i) < 2 * (ht q - 1)^3) :
    P.card ≤ 1806 ∧ (H.card:ℝ) < m q ∧ m q ≤ N := by
  sorry

end Graviterra.Height

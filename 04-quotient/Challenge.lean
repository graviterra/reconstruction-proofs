module
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.FieldSimp

/-! Graviterra · Projected lattice contacts and strict determinant obstruction.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/

@[expose] public section
noncomputable section
namespace Graviterra.FirstWin
open Set Matrix MeasureTheory
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}

def digits (V : Set E) (q : E) := insert 0 (insert q V)

structure Configuration (L : AddSubgroup E) (V : Set E) (q : E) (c : E →ₗ[ℝ] ℝ)
    (h : E → E →ₗ[ℝ] ℝ) : Prop where
  finite : V.Finite
  integral : digits V q ⊆ L
  cost : 0 < c q
  level : ∀ v ∈ V, 0 < c v ∧ c v < c q
  support : ∀ v ∈ V, h v v = 0 ∧ h v q = 1 ∧ ∀ w ∈ V, w ≠ v → 0 < h v w
  parity : ∀ x ∈ L, ∃ p ∈ digits V q, midpoint ℝ x p ∈ L
  empty : ∀ x ∈ L, x ∈ convexHull ℝ (digits V q) → x ∈ digits V q


theorem parity_descent (D : Set E) (fin : D.Finite) (bad : E → Prop)
    (step : ∀ x ∈ L, bad x → ∃ p ∈ D, midpoint ℝ x p ∈ L ∧ bad (midpoint ℝ x p))
    (start : ∃ x ∈ L, bad x) : ∃ z ∈ L, bad z ∧ z ∈ convexHull ℝ D := by
  sorry

theorem cheap (a : Configuration L V q c h) {x : E} (lx : x ∈ L)
    (cx : 0 ≤ c x) (tx : c x ≤ c q) (wx : ∀ v ∈ V, 0 ≤ h v x) :
    x = 0 ∨ x = q ∨ ∃ v ∈ V, ∃ n : ℕ, x = (n+1) • v := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {W : Type} [AddCommGroup W] [Module ℝ W] {π : E →ₗ[ℝ] W}

structure Projection (q : E) (π : E →ₗ[ℝ] W) : Prop where
  axis : π q = 0
  fiber : ∀ x y, π x = π y → ∃ r : ℝ, y = x + r • q

def slab (V : Set E) (h : E → E →ₗ[ℝ] ℝ) :=
  {x | ∀ v ∈ V, 0 ≤ h v x ∧ h v x ≤ 1}

def body (q : E) (K : Set E) (π : E →ₗ[ℝ] W) :=
  π '' {x | x ∈ K ∧ q - x ∈ K}

theorem strict_min (a : Configuration L V q c h) {x : E} (lx : x ∈ L)
    (nz : x ≠ 0) (cx : 0 ≤ c x) (tx : c x ≤ c q)
    (wx : ∀ v ∈ V, 0 < h v x) : x = q := by
  sorry

theorem lift_contacts (a : Configuration L V q c h) (p : Projection q π)
    {x : E} (hx : x ∈ slab V h) (ix : π x ∈ π '' (L : Set E)) (nx : π x ≠ 0) :
    x ∈ V ∧ q-x ∈ V ∧ ∀ z ∈ slab V h, π z = π x → z = x := by
  sorry

theorem quotient_points (a : Configuration L V q c h) (p : Projection q π)
    (K : Set E) (zero : (0:E) ∈ K) (top : q ∈ K) (rays : V ⊆ K)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) :
    body q K π ∩ π '' (L : Set E) = insert 0 (π '' {x | x ∈ V ∧ q-x ∈ V}) := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {W : Type} [AddCommGroup W] [Module ℝ W] {π : E →ₗ[ℝ] W}


def polar (K : Set E) (q : E) :=
  {f : E →ₗ[ℝ] ℝ | f q = 1 ∧ ∀ x ∈ K, 0 ≤ f x}

theorem primitive_top (a : Configuration L V q c h) (r : ℝ) (lr : r • q ∈ L) :
    ∃ n : ℤ, r = n := by
  sorry

theorem width (a : Configuration L V q c h) (p : Projection q π)
    (K : Set E) (rays : V ⊆ K) (weak : ∀ v ∈ V, ∀ y ∈ K, 0 ≤ h v y)
    (nv : V.Nonempty) {x : E} (lx : x ∈ L) (nx : π x ≠ 0) :
    (∃ f ∈ polar K q, ∃ g ∈ polar K q, 1 ≤ f x - g x) ∧
    ((∀ f ∈ polar K q, ∀ g ∈ polar K q, f x - g x ≤ 1) ↔
      ∃ v ∈ V, q-v ∈ V ∧ π v = π x) := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}

open MeasureTheory Module Filter Topology

abbrev grid (n : ℕ) := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

theorem boundary (a : Configuration L V q c h) (p : Projection q π)
    {x : E} (hx : x ∈ slab V h) (ix : π x ∈ π '' (L : Set E)) (nx : π x ≠ 0) :
    π x ∉ interior (π '' slab V h) := by
  sorry

theorem volume_slab (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) :
    volume (π '' slab V h) ≤ 2 ^ n := by
  sorry

theorem volume_body (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) (K : Set E)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) :
    volume (body q K π) ≤ 2 ^ n := by
  sorry

theorem compact_packing [NeZero n] (Z : Set (Fin n → ℝ))
    (conv : Convex ℝ Z) (comp : IsCompact Z) (sym : ∀ x ∈ Z, -x ∈ Z)
    (avoid : ∀ x ∈ Z, x ∈ grid n → x = 0) : volume Z < 2 ^ n := by
  sorry

end

section
open Matrix MeasureTheory
variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def pole (n : ℕ) : Row (n+1) := Pi.single 0 1

def drop (n : ℕ) : Row (n+1) →ₗ[ℝ] Row n where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zone (M : Sq (n+1)) : Set (Row n) :=
  ((drop n).comp (Matrix.mulVecLin M)) '' Icc 0 1

theorem pole_projection (n : ℕ) : Projection (pole n) (drop n) := by
  sorry

theorem volume_zone (M : Sq (n+1)) (sum : M *ᵥ 1 = pole n)
    (reg : M.det ≠ 0) : ENNReal.ofReal (((n : ℝ)+1) * |M.det|) ≤ volume (zone M) := by
  sorry

end

section
variable {n : ℕ}
  {L : AddSubgroup (Row (n+1))} [DiscreteTopology L] {V : Set (Row (n+1))}
  {c : Row (n+1) →ₗ[ℝ] ℝ} {h : Row (n+1) → Row (n+1) →ₗ[ℝ] ℝ}
  {A : Sq (n+1)} {t : Row (n+1)}

theorem zone_avoids (a : Configuration L V (pole n) c h)
    (lattice : drop n '' (L : Set (Row (n+1))) = (grid n : Set (Row n)))
    (dim : 2 ≤ n) (rays : ∀ i, A.col i ∈ V) (regular : A.det ≠ 0)
    (pos : ∀ i, 0 < t i) (rep : A *ᵥ t = pole n) :
    ∀ z ∈ zone (A * diagonal t), z ∈ grid n → z = 0 := by
  sorry

theorem determinant_bound (a : Configuration L V (pole n) c h)
    (lattice : drop n '' (L : Set (Row (n+1))) = (grid n : Set (Row n)))
    (dim : 2 ≤ n) (rays : ∀ i, A.col i ∈ V) (regular : A.det ≠ 0)
    (pos : ∀ i, 0 < t i) (rep : A *ᵥ t = pole n) :
    ((n:ℝ)+1) * |A.det| * ∏ i, t i < 2 ^ n := by
  sorry

end

section
def height (x : Row 4) := (∑ i, x i) - 1
def anchors (D : Sq 4) (x : Row 4) :=
  -(D * (1 + replicateCol Unit (-x) * replicateRow Unit 1))
variable {L : AddSubgroup (Row 4)} [DiscreteTopology L] {V : Set (Row 4)}
  {c : Row 4 →ₗ[ℝ] ℝ} {h : Row 4 → Row 4 →ₗ[ℝ] ℝ} {D : Sq 4} {x : Row 4}

theorem simple_bound (a : Configuration L V (pole 3) c h)
    (lattice : drop 3 '' (L : Set (Row 4)) = (grid 3 : Set (Row 3)))
    (rep : D *ᵥ x = pole 3) (reg : D.det ≠ 0) (gt : ∀ i, 1 < x i)
    (rays : ∀ i, pole 3 - D.col i ∈ V) :
    |D.det| * ∏ i, x i < 2 * (height x)^3 := by
  sorry

end

/-- One integer lattice realizes every premise of both estimates at once.
The supporting forms are indexed by contacts. No linear functional on the
index space takes the constant value one on those contacts. -/
theorem rank_four_witness :
    ∃ (V : Set (Row 4)) (c : Row 4 →ₗ[ℝ] ℝ) (h : Row 4 → Row 4 →ₗ[ℝ] ℝ)
      (D A : Sq 4) (x t : Row 4),
      Configuration (grid 4) V (pole 3) c h ∧
      drop 3 '' (grid 4 : Set (Row 4)) = (grid 3 : Set (Row 3)) ∧
      x = ![3, 7, 9, 11] ∧ D.det = 1 ∧ D *ᵥ x = pole 3 ∧ D.det ≠ 0 ∧
      (∀ i, 1 < x i) ∧ (∀ i, pole 3 - D.col i ∈ V) ∧
      A = anchors D x ∧ A.det = -29 ∧ t = (29 : ℝ)⁻¹ • x ∧
      (∀ i, A.col i ∈ V) ∧ A.det ≠ 0 ∧ (∀ i, 0 < t i) ∧ A *ᵥ t = pole 3 ∧
      ¬ ∃ ℓ : Row 4 →ₗ[ℝ] ℝ, ∀ v ∈ V, ℓ v = 1 := by
  sorry

end Graviterra.FirstWin

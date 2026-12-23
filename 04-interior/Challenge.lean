module
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Graviterra · Interior and real polar width of the first-win body.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/

@[expose] public section
noncomputable section
namespace Graviterra.FirstWin
open Set MeasureTheory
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

def polar (K : Set E) (q : E) :=
  {f : E →ₗ[ℝ] ℝ | f q = 1 ∧ ∀ x ∈ K, 0 ≤ f x}
end

abbrev grid (n : ℕ) := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup


section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}

theorem support_order (a : Configuration L V q c h) (ne : V.Nonempty)
    (f : E →ₗ[ℝ] ℝ) (low : ∀ p ∈ digits V q, f q ≤ f p) (x : E) (lx : x ∈ L)
    (win : ∀ v ∈ V, 0 < h v x) : f x ≤ f q := by
  sorry

theorem contacts_many (a : Configuration L V q c h) (ne : V.Nonempty) :
    V.Nontrivial := by
  sorry

theorem dual_digits (a : Configuration L V q c h) (many : V.Nontrivial)
    (f : E →ₗ[ℝ] ℝ) (nn : ∀ v ∈ V, 0 ≤ f v) (lo : f q ≤ 0) :
    ∀ p ∈ digits V q, f p = 0 := by
  sorry

theorem lattice_vanish (a : Configuration L V q c h) (f : E →ₗ[ℝ] ℝ)
    (zero : ∀ p ∈ digits V q, f p = 0) : ∀ x ∈ L, f x = 0 := by
  sorry

theorem dual_positive (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0)
    (f : E →ₗ[ℝ] ℝ) (ne : f ≠ 0) (nn : ∀ v ∈ V, 0 ≤ f v) : 0 < f q := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}

theorem span_contacts (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0) :
    Submodule.span ℝ V = ⊤ := by
  sorry

theorem cone_interior (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0) :
    q ∈ interior (PointedCone.hull ℝ V : Set E) := by
  sorry

theorem cone_interior_of_span (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : Submodule.span ℝ (L : Set E) = ⊤) :
    q ∈ interior (PointedCone.hull ℝ V : Set E) := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

theorem grid_contacts [NeZero n] (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) :
    V.Nontrivial := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem interior_body_subset_slab (a : Configuration L V q c h) (K : Set E)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) :
    interior (body q K π) ⊆ interior (π '' slab V h) := by
  sorry

theorem body_boundary (a : Configuration L V q c h) (p : Projection q π) (K : Set E)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) {z : Fin n → ℝ}
    (hz : z ∈ body q K π) (iz : z ∈ π '' (L : Set E)) (nz : z ≠ 0) :
    z ∈ frontier (body q K π) := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem compact_lifts (a : Configuration L V q c h) :
    IsCompact {x | x ∈ PointedCone.hull ℝ V ∧ q-x ∈ PointedCone.hull ℝ V} := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

theorem first_win_body [NeZero n] (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) :
    let K : Set E := PointedCone.hull ℝ V
    let B := body q K π
    q ∈ interior K ∧ IsCompact B ∧ Convex ℝ B ∧ (∀ z ∈ B, -z ∈ B) ∧
    (0 : Fin n → ℝ) ∈ interior B ∧
    B ∩ (grid n : Set (Fin n → ℝ)) = insert 0 (π '' {x | x ∈ V ∧ q-x ∈ V}) ∧
    (∀ z ∈ B, z ∈ grid n → z ≠ 0 → z ∈ frontier B) ∧
    interior B ∩ (grid n : Set (Fin n → ℝ)) = {0} ∧
    volume B ≤ 2 ^ n := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {W : Type} [AddCommGroup W] [Module ℝ W] {π : E →ₗ[ℝ] W}

theorem polar_test (a : Configuration L V q c h) (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0) (x : E) :
    x ∈ PointedCone.hull ℝ V ↔
      ∀ f ∈ polar (PointedCone.hull ℝ V) q, 0 ≤ f x := by
  sorry

theorem real_width (a : Configuration L V q c h) (p : Projection q π)
    (many : V.Nontrivial)
    (full : ∀ f : E →ₗ[ℝ] ℝ, (∀ x ∈ L, f x = 0) → f = 0) (x : E) :
    let K : Set E := PointedCone.hull ℝ V
    π x ∈ body q K π ↔ ∀ f ∈ polar K q, ∀ g ∈ polar K q, f x - g x ≤ 1 := by
  sorry

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}
variable {K : Set E}
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}

theorem polar_compact (top : q ∈ interior K) :
    IsCompact {f : StrongDual ℝ E | f.toLinearMap ∈ polar K q} := by
  sorry

theorem polar_interval (top : q ∈ interior K) (ne : (polar K q).Nonempty)
    (x : E) : ∃ l u : ℝ, l ≤ u ∧ (fun f : E →ₗ[ℝ] ℝ => f x) '' polar K q = Icc l u := by
  sorry

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
theorem polar_by_contacts (a : Configuration L V q c h) :
    polar (PointedCone.hull ℝ V) q =
      {f : E →ₗ[ℝ] ℝ | f q = 1 ∧ ∀ v ∈ V, 0 ≤ f v} := by
  sorry

theorem width_interval [NeZero n] (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) (x : E) :
    let K : Set E := PointedCone.hull ℝ V
    ∃ l u : ℝ, l ≤ u ∧ (fun f : E →ₗ[ℝ] ℝ => f x) '' polar K q = Icc l u ∧
      (π x ∈ body q K π ↔ u-l ≤ 1) ∧
      (x ∈ L → π x ≠ 0 → 1 ≤ u-l ∧
        (u-l = 1 ↔ ∃ v ∈ V, q-v ∈ V ∧ π v = π x)) := by
  sorry

end

end Graviterra.FirstWin


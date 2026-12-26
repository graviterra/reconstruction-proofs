module
public import TetraStereo.GameField

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField
namespace Graviterra.Absorption.Pencil

/-- The rational coarse pencil of GAMES §1 before any replication. -/
structure Coarse (α ε μ : ℝ) {n : ℕ} (D Q : Matrix (Fin n) (Fin n) ℚ)
    (x y : Fin n → ℝ) : Prop where
  degree : (minpoly ℚ α).natDegree = n
  xsum : ∑ i, x i = 1
  ysum : ∑ i, y i = 1
  xpos : ∀ i, 0 < x i
  ypos : ∀ i, 0 < y i
  xclose : ∀ i, |(n:ℝ)*x i - 1| < ε
  yclose : ∀ i, |(n:ℝ)*y i - 1| < ε
  xspan : Submodule.span ℚ (Set.range x) = ℚ⟮α⟯.toSubalgebra.toSubmodule
  yspan : Submodule.span ℚ (Set.range y) = ℚ⟮α⟯.toSubalgebra.toSubmodule
  xind : LinearIndependent ℚ x
  yind : LinearIndependent ℚ y
  entries : ∀ i j, 0 < D i j ∧ D i j < Q i j ∧ Q i j < 1
  qclose : ∀ i j, |(Q i j:ℝ) - μ| < ε
  dclose : ∀ i j, |(D i j:ℝ) - μ * α| < ε
  right : liftQ D *ᵥ y = α • (liftQ Q *ᵥ y)
  left : x ᵥ* liftQ D = α • (x ᵥ* liftQ Q)
  normalized : x ⬝ᵥ (liftQ Q *ᵥ y) = μ
  right_unique : ∀ z, liftQ D *ᵥ z = α • (liftQ Q *ᵥ z) → ∃ c : ℝ, z = c • y
  left_unique : ∀ z, z ᵥ* liftQ D = α • (z ᵥ* liftQ Q) → ∃ c : ℝ, z = c • x
  inv : IsUnit Q.det

end Graviterra.Absorption.Pencil

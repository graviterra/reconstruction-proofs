module
public import TetraStereo.ConstructionLower
public import TetraStereo.GameNecessity
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
/-! Graviterra • invertibility forced by full algebraic degree, even for signed equalizers. -/
open Matrix Polynomial Module
open Graviterra.Absorption
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem full_degree_rows (α : ℝ) (hd : (minpoly ℚ α).natDegree = n+1)
    (Q B : Mat n ℚ) (x y : Vec n ℝ)
    (hr : cast B *ᵥ y = α • (cast Q *ᵥ y))
    (hl : x ᵥ* cast B = α • (x ᵥ* cast Q))
    (hne : x ⬝ᵥ (cast Q *ᵥ y) ≠ 0) :
    LinearIndependent ℚ (cast Q *ᵥ y) := by
  let U := Submodule.span ℚ (Set.range (cast Q *ᵥ y))
  let := Module.Finite.span_of_finite ℚ (Set.finite_range (cast Q *ᵥ y))
  have h' : ∀ j, linQ (fun j i => B i j) x j = α * linQ (fun j i => Q i j) x j :=
    fun j => by simpa [linQ,Matrix.vecMul,dotProduct,mul_comm,cast] using congrFun hl j
  have h := (pencil_degree α B Q x y (congrFun hr) h' hne U
    (fun i => Submodule.subset_span ⟨i,rfl⟩)).2
  rw [linearIndependent_iff_card_le_finrank_span,Fintype.card_fin]
  rw [hd] at h
  simpa only [Set.finrank,U] using h

theorem unit_rows (Q : Mat n ℚ) (y : Vec n ℝ)
    (h : LinearIndependent ℚ (cast Q *ᵥ y)) : IsUnit Q := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro v w hv
  change v ᵥ* Q = w ᵥ* Q at hv
  have hz : (v-w) ᵥ* Q = 0 := by rw [Matrix.sub_vecMul,hv,sub_self]
  have h₁ : ∑ i, (v-w) i • (cast Q *ᵥ y) i = 0 := by
    have hr : castv (v-w) ᵥ* cast Q = 0 := by
      funext i
      have hi := congrFun hz i
      change ∑ j, ((v-w) j : ℝ) * (Q j i : ℝ) = 0
      change ∑ j, (v-w) j * Q j i = 0 at hi
      exact_mod_cast hi
    simp only [Algebra.smul_def]
    change castv (v-w) ⬝ᵥ (cast Q *ᵥ y) = 0
    rw [Matrix.dotProduct_mulVec,hr,zero_dotProduct]
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h _ h₁))

theorem full_degree_unit (α : ℝ) (hd : (minpoly ℚ α).natDegree = n+1)
    (Q B : Mat n ℚ) (x y : Vec n ℝ)
    (hr : cast B *ᵥ y = α • (cast Q *ᵥ y))
    (hl : x ᵥ* cast B = α • (x ᵥ* cast Q))
    (hne : x ⬝ᵥ (cast Q *ᵥ y) ≠ 0) : IsUnit Q :=
  unit_rows Q y (full_degree_rows α hd Q B x y hr hl hne)

theorem full_degree_lower (α : ℝ) (ha : Irrational α)
    (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Q B : Mat n ℚ) (x y : Vec n ℝ),
      (∀ i j, Q i j = 0 ∨ Q i j = 1) →
      cast B *ᵥ y = α • (cast Q *ᵥ y) → x ᵥ* cast B = α • (x ᵥ* cast Q) →
      x ⬝ᵥ (cast Q *ᵥ y) ≠ 0 →
      ∀ H : ℝ, (∀ i j, |cast B i j - α * cast Q i j| ≤ H) → c ≤ H := by
  obtain ⟨c,hc,hC⟩ := arbitrary_mask_lower α ha hd
  refine ⟨c,hc,fun Q B x y he hr hl hne => hC Q B y
    (full_degree_unit α hd Q B x y hr hl hne) he ?_ hr⟩
  rintro rfl
  simp at hne


theorem independent_law (Q : Mat n ℚ) (y : Vec n ℝ)
    (h : LinearIndependent ℚ (cast Q *ᵥ y)) : LinearIndependent ℚ y := by
  apply Fintype.linearIndependent_iff.mpr
  intro v hv i
  obtain ⟨w,hw⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr (unit_rows Q y h) v
  change w ᵥ* Q = v at hw
  subst v
  have hw₁ : castv (w ᵥ* Q) = castv w ᵥ* cast Q := by
    ext j
    simp [castv,cast,Matrix.vecMul,dotProduct]
  have hw₂ : ∑ i, w i • (cast Q *ᵥ y) i = 0 := by
    change castv w ⬝ᵥ (cast Q *ᵥ y) = 0
    rw [Matrix.dotProduct_mulVec,←hw₁]
    exact hv
  have hz : w = 0 := funext (Fintype.linearIndependent_iff.mp h _ hw₂)
  simp [hz]

theorem independent_both (α : ℝ) (hd : (minpoly ℚ α).natDegree = n+1)
    (Q B : Mat n ℚ) (x y : Vec n ℝ)
    (hr : cast B *ᵥ y = α • (cast Q *ᵥ y))
    (hl : x ᵥ* cast B = α • (x ᵥ* cast Q))
    (hne : x ⬝ᵥ (cast Q *ᵥ y) ≠ 0) :
    LinearIndependent ℚ x ∧ LinearIndependent ℚ y := by
  refine ⟨independent_law Qᵀ x ?_,independent_law Q y (full_degree_rows α hd Q B x y hr hl hne)⟩
  have ht (A : Mat n ℚ) : cast Aᵀ = (cast A)ᵀ := rfl
  apply full_degree_rows α hd Qᵀ Bᵀ y x
  · rw [ht,ht,Matrix.mulVec_transpose,Matrix.mulVec_transpose,hl]
  · rw [ht,ht,Matrix.vecMul_transpose,Matrix.vecMul_transpose,hr]
  · rw [ht,Matrix.mulVec_transpose,dotProduct_comm,← Matrix.dotProduct_mulVec]
    exact hne


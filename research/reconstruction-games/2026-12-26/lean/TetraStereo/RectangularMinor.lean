module
public import TetraStereo.AbsorbingRank
public import TetraStereo.ConstructionLower
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Graviterra • a nonsingular rectangular minor retaining the left equalizer. -/
@[expose] public noncomputable section
open Matrix Module Finset
open scoped Classical
open Graviterra.Construction
namespace Graviterra.Absorption.Game
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α : ℝ} {n : ℕ}

/-- At full row rank, take all rows and a basis from the columns. -/
theorem square_selection (A : Matrix I J ℚ) (hi : Fintype.card I = n)
    (hr : n ≤ A.rank) :
    ∃ (u : Fin n ≃ I) (v : Fin n ↪ J), IsUnit ((A.submatrix u v)ᵀ) := by
  let u := (Fintype.equivFinOfCardEq hi).symm
  let D := A.submatrix u (Equiv.refl J)
  obtain ⟨K,k,hk,hsp,hli⟩ := exists_linearIndependent' ℚ D.col
  let := Fintype.ofInjective k hk
  have hc : Fintype.card K = n := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli,Set.finrank,hsp,
        Matrix.finrank_span_range_col,show D = _ from rfl,Matrix.rank_submatrix]
    exact le_antisymm (A.rank_le_card_height.trans_eq hi) hr
  let φ := (Fintype.equivFinOfCardEq hc).symm
  let v : Fin n ↪ J := ⟨k ∘ φ,hk.comp φ.injective⟩
  refine ⟨u,v,Matrix.vecMul_injective_iff_isUnit.mp (Matrix.vecMul_injective_iff.mpr ?_)⟩
  exact hli.comp φ φ.injective

/-- The selected minor is transposed so the retained left law is a right kernel vector. -/
theorem row_minor [Nonempty I] (hd : (minpoly ℚ α).natDegree = n+1)
    (hi : Fintype.card I = n+1) (H : G.Equalizers α) :
    ∃ (u : Fin (n+1) ≃ I) (v : Fin (n+1) ↪ J) (y : Vec n ℝ),
      let Q := (G.incidence.submatrix u v)ᵀ
      let B := ((Matrix.of G.A).submatrix u v)ᵀ
      IsUnit Q ∧ (∀ i j, Q i j = 0 ∨ Q i j = 1) ∧ (∀ i, 0 < y i) ∧
      cast B *ᵥ y = α • (cast Q *ᵥ y) ∧
      ∀ i j, cast B i j - α * cast Q i j = G.gap α (u j) (v i) := by
  obtain ⟨u,v,hQ⟩ := square_selection G.incidence hi (hd ▸ degree_le_rank H)
  obtain ⟨x,_,hx,_⟩ := H
  let Q₀ := (G.incidence.submatrix u v)ᵀ
  let B := ((Matrix.of G.A).submatrix u v)ᵀ
  let y := x ∘ u
  have he (i j) : cast B i j - α * cast Q₀ i j = G.gap α (u j) (v i) :=
    (gap_lin G _ _ α).symm
  refine ⟨u,v,y,hQ,fun i j => ?_,fun i => hx.1 _,?_,he⟩
  · change G.Q (u j) (v i) = 0 ∨ G.Q (u j) (v i) = 1
    unfold Q
    split <;> simp
  · ext i
    change (∑ j, cast B i j * y j) = α * ∑ j, cast Q₀ i j * y j
    apply sub_eq_zero.mp
    rw [mul_sum,← sum_sub_distrib,← hx.2.2 (v i),← Equiv.sum_comp u]
    refine sum_congr rfl fun j _ => ?_
    rw [← he]
    change cast B i j * y j - α * (cast Q₀ i j * y j) =
      y j * (cast B i j - α * cast Q₀ i j)
    ring

end Graviterra.Absorption.Game


module
public import TetraStereo.RectangularMinor

/-! Graviterra • dimension-only obstruction to arbitrarily tight localization. -/
@[expose] public noncomputable section
open Matrix Module Finset
open scoped Classical
open Graviterra.Construction
namespace Graviterra.Absorption.Game
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α : ℝ} {n : ℕ}

/-- An oriented square minor captures a positive one-sided equalizer. All selected
entries come from the original game. Its characteristic polynomial is exact. -/
theorem extremal_minor (ha : α ≠ 0) (H : G.Limit α)
    (hd : (minpoly ℚ α).natDegree = n+1)
    (hc : min (Fintype.card I) (Fintype.card J) ≤ n+1) :
    ∃ (R B : Mat n ℚ) (y : Vec n ℝ),
      IsUnit R ∧ (∀ i j, R i j = 0 ∨ R i j = 1) ∧ (∀ i, 0 < y i) ∧
      cast B *ᵥ y = α • (cast R *ᵥ y) ∧
      (R⁻¹ * B).charpoly = minpoly ℚ α ∧
      (∀ i j, ∃ a b, cast B i j - α * cast R i j = G.gap α a b) := by
  suffices h : ∃ (R B : Mat n ℚ) (y : Vec n ℝ),
      IsUnit R ∧ (∀ i j, R i j = 0 ∨ R i j = 1) ∧ (∀ i, 0 < y i) ∧
      cast B *ᵥ y = α • (cast R *ᵥ y) ∧
      (∀ i j, ∃ a b, cast B i j - α * cast R i j = G.gap α a b) by
    obtain ⟨R,B,y,hR,hb,hy,he,hw⟩ := h
    refine ⟨R,B,y,hR,hb,hy,he,?_,hw⟩
    have hI : cast R⁻¹ * cast R = 1 := by
      rw [← mul_cast,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det R).mp hR)]
      ext i j; by_cases h : i=j <;> simp [Construction.cast,h,Matrix.one_apply]
    apply full_charpoly _ α hd (v:=y) (fun h => (hy 0).ne' (congrFun h 0))
    rw [mul_cast,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,hI,Matrix.one_mulVec]
  obtain ⟨p,q,_,_,h⟩ := extract ha H
  obtain ⟨_,hi,hj⟩ := equalizers_degree _ h
  have hp := Fintype.card_le_of_injective _ (Subtype.val_injective (p:=p))
  have hq := Fintype.card_le_of_injective _ (Subtype.val_injective (p:=q))
  rcases le_total (Fintype.card I) (Fintype.card J) with hle|hle
  · have h' : Fintype.card (Subtype p) = n+1 := by omega
    obtain ⟨u,v,y,hR,hb,hy,he,hw⟩ := row_minor hd h' h
    exact ⟨_,_,_,hR,hb,hy,he,fun i j => ⟨(u j).val,(v i).val,hw i j⟩⟩
  · have h' : Fintype.card (Subtype q) = n+1 := by omega
    obtain ⟨u,v,y,hR,hb,hy,he,hw⟩ := row_minor hd h' (swap h)
    exact ⟨_,_,_,hR,hb,hy,he,fun i j => ⟨(v i).val,(u j).val,hw i j⟩⟩

/-- A single constant works across both orientations and all sizes of the larger menu. -/
theorem rectangular_lower (α : ℝ) (ha : Irrational α)
    (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K L : Type} [Fintype K] [Fintype L] (G : Game K L),
      G.Limit α → min (Fintype.card K) (Fintype.card L) ≤ n+1 →
      ∀ H : ℝ, (∀ i j, |G.gap α i j| ≤ H) → c ≤ H := by
  obtain ⟨c,hc,ht⟩ := arbitrary_mask_lower α ha hd
  refine ⟨c,hc,?_⟩
  intro K L _ _ G hlim hcard H hH
  obtain ⟨R,B,y,hR,hb,hy,he,_,hw⟩ := extremal_minor ha.ne_zero hlim hd hcard
  refine ht R B y hR hb (fun h => (hy 0).ne' (congrFun h 0)) he H (fun i j => ?_)
  obtain ⟨a,b,h⟩ := hw i j
  rw [h]
  exact hH a b

/-- For every sufficiently localized realization both menus must exceed the degree.
Only absorbing cells are constrained. No hypothesis about limit equalizers is used. -/
theorem localization_cost (α : ℝ) (ha : Irrational α) (halg : IsAlgebraic ℚ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K L : Type} [Fintype K] [Fintype L] (G : Game K L),
      G.Limit α → (∀ i j, ¬G.loop i j → |(G.reward i j:ℝ) - α| < c) →
      (minpoly ℚ α).natDegree + 1 ≤ min (Fintype.card K) (Fintype.card L) := by
  have hd₀ := (minpoly.two_le_natDegree_iff halg.isIntegral).mpr ha
  obtain ⟨n,hd⟩ := Nat.exists_eq_succ_of_ne_zero
    (show (minpoly ℚ α).natDegree ≠ 0 by omega)
  obtain ⟨c,hc,ht⟩ := rectangular_lower α ha hd
  refine ⟨c/2,half_pos hc,?_⟩
  intro K L _ _ G H hr
  by_contra! hn
  have h := ht G H (by omega) (c/2) (by
    intro i j
    by_cases e : G.loop i j
    · simp [gap,e,(half_pos hc).le]
    · simpa only [gap,ite_eq_right e] using (hr i j e).le)
  linarith

end Graviterra.Absorption.Game


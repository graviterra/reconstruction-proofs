module
public import TetraStereo.SynthesisSpectrum

@[expose] public section
/-! Graviterra · The binary discounted-limit spectrum with no equalizer hypothesis. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α δ : ℝ}


theorem saddle_bounds {x : Mix I} {y : Mix J} (bin : Spectral.Binary G)
    (hd : 0 < δ) (hu : δ ≤ 1) (h : G.DiscountSaddle δ α x y) : 0 ≤ α ∧ α ≤ 1 := by
  constructor
  · by_contra! ha
    obtain ⟨i,_⟩ := pos_mass x
    apply (mul_neg_of_pos_of_neg hd ha).not_ge
    apply le_trans _ (h.col i)
    refine sum_nonneg fun j _ => mul_nonneg (y.nonneg j) ?_
    have l : (1-δ)*α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) ha.le
    by_cases e : G.loop i j
    · simp [gap,e]
    · rcases bin _ _ e with b|b <;> simp [gap,e,b] <;> linarith
  · by_contra! ha
    obtain ⟨j,_⟩ := pos_mass y
    let a := max 0 (1-(1-δ)*α)
    have lt : a < δ*α := max_lt (mul_pos hd (one_pos.trans ha)) (by linarith)
    apply lt.not_ge
    apply (h.row j).trans
    conv_rhs => rw [← one_mul a,←x.prob,sum_mul]
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (x.nonneg i)
    by_cases e : G.loop i j
    · simpa only [gap,e,↓reduceIte] using le_max_left (0:ℝ) (1-(1-δ)*α)
    · apply le_trans _ (le_max_right _ _)
      rcases bin _ _ e with b|b <;> simp [gap,e,b]

theorem limits (bin : Spectral.Binary G) (h : G.Limit α) :
    IsAlgebraic ℚ α ∧ 0 ≤ α ∧ α ≤ 1 := by
  refine ⟨algebraic_limit h,?_⟩
  obtain ⟨_,_,_,_,d,_,lim,s⟩ := h
  have H (n) := saddle_bounds bin (d n).1 (d n).2 (s n)
  exact ⟨ge_of_tendsto lim (Eventually.of_forall fun n => (H n).1),
    le_of_tendsto lim (Eventually.of_forall fun n => (H n).2)⟩

theorem limit_spectrum (α : ℝ) :
    (∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (G : Game I J),
      Spectral.Binary G ∧ G.Limit α) ↔ IsAlgebraic ℚ α ∧ 0 ≤ α ∧ α ≤ 1 := by
  constructor
  · rintro ⟨I,J,_,_,G,b,h⟩
    exact limits b h
  · rintro ⟨a,l,u⟩
    obtain ⟨T,_,_,G,b,_,_,_,h,_⟩ := (binary_values α l u).mp a
    exact ⟨T,T,inferInstance,inferInstance,G,fun i j _ => b i j,h⟩

end Graviterra.Absorption.Binary

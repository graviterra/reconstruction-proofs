module
public import TetraStereo.CostRound
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.FunProp

/-! # Graviterra · Triangular composition of lower certificates

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical

namespace Graviterra.Cost
variable {I J : Type} [Fintype I] [Fintype J]
variable {F : ℝ → Matrix I I ℝ} {G : ℝ → Matrix J J ℝ}
variable {c d κ β : ℝ} {h : ℕ}

def couple {U V : Type} (κ β : ℝ) (F : ℝ → Matrix U U ℝ) (G : ℝ → Matrix V V ℝ)
    (δ : ℝ) :=
  fromBlocks (F δ) (of fun _ _ => -(κ-δ*β)) 0 (G δ)

theorem select_lower (_hc : 0 < c) (hd : 0 < d) (hk : 0 < κ)
    {a : ℝ} (ha : 0 < a) (ha' : a < κ*c*d) :
    ∃ b e : ℝ, 0 < b ∧ b < c ∧ 0 < e ∧ e < d ∧ a < κ*b*e := by
  obtain ⟨b,hb,hc'⟩ := exists_between ((div_lt_iff₀ (mul_pos hk hd)).mpr
    (show a < c*(κ*d) by linarith))
  have hb' : 0 < b := (div_pos ha (mul_pos hk hd)).trans hb
  have t := (div_lt_iff₀ (mul_pos hk hd)).mp hb
  obtain ⟨e,he,he'⟩ := exists_between ((div_lt_iff₀ (mul_pos hk hb')).mpr
    (show a < d*(κ*b) by linarith))
  exact ⟨b,e,hb',hc',(div_pos ha (mul_pos hk hb')).trans he,he',
    by linarith [(div_lt_iff₀ (mul_pos hk hb')).mp he]⟩

theorem Dual.couple (f : Dual F 1 c) (g : Dual G h d) (hc : 0 < c) (hd : 0 < d)
    (hk : 0 < κ) (hh : 0 < h) (β : ℝ) :
    Dual (couple κ β F G) (h+1) (κ*c*d) := by
  intro a ha ha'
  obtain ⟨b,e,hb,hbc,he,hed,hae⟩ := select_lower hc hd hk ha ha'
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ^h*b < a := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (by fun_prop : ContinuousAt (fun δ : ℝ => δ^h*b) 0).eventually_lt continuousAt_const
      (by simpa [zero_pow hh.ne'] using ha)
  have ok : ∀ᶠ δ in 𝓝[>] (0:ℝ), a ≤ (κ-δ*β)*b*e := by
    filter_upwards [small_scale hae (β*b*e)] with δ hδ
    linarith
  filter_upwards [f b hb hbc,g e he hed,ht,ok,self_mem_nhdsWithin]
    with δ ⟨x,hx,sx,bx⟩ ⟨y,hy,sy,by'⟩ ht' hn hp
  have hp' : 0 < δ := hp
  let l := (a-δ^h*b)/e
  have hl : 0 < l := div_pos (sub_pos.mpr ht') he
  have hl' : l ≤ (κ-δ*β)*b := (div_le_iff₀ he).mpr <|
    (sub_le_self _ (by positivity)).trans hn
  refine ⟨Sum.elim (δ^h • x) (l • y),?_,?_,?_⟩
  · rintro (i|i)
    · exact mul_nonneg (pow_pos hp' h).le (hx i)
    · exact mul_nonneg hl.le (hy i)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,← mul_sum,sx,sy]
    rw [show l*e = a-δ^h*b from div_mul_cancel₀ _ he.ne']
    ring
  · rintro (j|j)
    · simp only [Cost.couple,vecMul_fromBlocks,Sum.elim_inl,vecMul_zero,add_zero]
      change ((δ^h • x) ᵥ* F δ) j ≤ _
      rw [smul_vecMul,Pi.smul_apply,smul_eq_mul,pow_succ]
      exact mul_le_mul_of_nonneg_left (by simpa using bx j) (pow_pos hp' _).le
    · simp only [Cost.couple,vecMul_fromBlocks,Sum.elim_inr]
      change ((δ^h • x) ᵥ* (of fun (_:I) (_:J) => -(κ-δ*β)) + (l • y) ᵥ* G δ) j ≤ _
      rw [Pi.add_apply,smul_vecMul,smul_vecMul,Pi.smul_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul]
      have ev : (x ᵥ* (of fun (_:I) (_:J) => -(κ-δ*β))) j = b * (-(κ-δ*β)) := by
        simp [vecMul,dotProduct,← sum_mul,sx]
      rw [ev]
      apply le_trans _ (show 0 ≤ δ^(h+1) by positivity)
      linarith [mul_le_mul_of_nonneg_left (by' j) hl.le,
        mul_le_mul_of_nonneg_left hl' (pow_pos hp' h).le]

end Graviterra.Cost

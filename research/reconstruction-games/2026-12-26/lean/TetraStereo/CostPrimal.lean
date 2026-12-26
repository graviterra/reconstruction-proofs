module
public import TetraStereo.CostDual

/-! # Graviterra · Integer upper certificates for triangular composition

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical

namespace Graviterra.Cost
variable {I J : Type} [Fintype I] [Fintype J]
variable {F : ℝ → Matrix I I ℝ} {G : ℝ → Matrix J J ℝ}
variable {c d κ β : ℝ} {h : ℕ}

theorem select_upper (hc : 0 < c) (hd : 0 < d) (hk : 0 < κ)
    {a m : ℝ} (hm : 0 < m) (ha : m*(κ*c*d) < a) :
    ∃ b e : ℝ, c < b ∧ m*d < e ∧ κ*b*e < a := by
  obtain ⟨b,hb,hc'⟩ := exists_between ((lt_div_iff₀ (mul_pos hk (mul_pos hm hd))).mpr
    (show c*(κ*(m*d)) < a by linarith))
  have hb' := hc.trans hb
  have t := (lt_div_iff₀ (mul_pos hk (mul_pos hm hd))).mp hc'
  obtain ⟨e,he,he'⟩ := exists_between ((lt_div_iff₀ (mul_pos hk hb')).mpr
    (show m*d*(κ*b) < a by linarith))
  exact ⟨b,e,hb,he,by linarith [(lt_div_iff₀ (mul_pos hk hb')).mp he']⟩

theorem step_size {m a b e X Y δ K : ℝ} (hm : 0 < m) (hk : 0 < κ)
    (hx : 0 ≤ X) (he : 0 ≤ e)
    (hd : 0 < δ) (hX : δ*X ≤ b) (hY : δ^h*Y ≤ e)
    (hK : K ≤ m+κ*Y+1) (limit : (δ^h*(m+1)+κ*e)*b + δ*e ≤ a) :
    δ^(h+1)*(K*X+Y) ≤ a := by
  have su : δ^h*K ≤ δ^h*(m+1)+κ*e := by
    linarith [mul_le_mul_of_nonneg_left hK (pow_pos hd h).le, mul_le_mul_of_nonneg_left hY hk.le]
  apply le_trans _ limit
  rw [show δ^(h+1)*(K*X+Y) = δ^h*K*(δ*X)+δ*(δ^h*Y) by ring]
  exact add_le_add (mul_le_mul su hX (mul_nonneg hd.le hx) (by positivity))
    (mul_le_mul_of_nonneg_left hY hd.le)

theorem Primal.couple (f : Primal F 1 c) (g : Primal G h d) (hc : 0 < c) (hd : 0 < d)
    (hk : 0 < κ) (hh : 0 < h) (hβ : 0 ≤ β) :
    Primal (couple κ β F G) (h+1) (κ*c*d) := by
  intro m a hm ha
  obtain ⟨b,e,hbc,hed,hae⟩ := select_upper hc hd hk hm ha
  have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), (δ^h*(m+1)+κ*e)*b + δ*e ≤ a := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    apply Eventually.mono <| (by fun_prop :
      ContinuousAt (fun δ : ℝ => (δ^h*(m+1)+κ*e)*b + δ*e) 0).eventually_lt continuousAt_const
      (show ((0:ℝ)^h*(m+1)+κ*e)*b + 0*e < a by rw [zero_pow hh.ne'];linarith)
    exact fun _ h' => h'.le
  filter_upwards [f 1 b one_pos (by simpa using hbc),g m e hm hed,ht,self_mem_nhdsWithin]
    with δ ⟨x,hx,sx⟩ ⟨y,hy,sy⟩ hlimit hp
  have hp' : 0 < δ := hp
  let Y := ∑ j, (y j:ℝ)
  have hY : 0 ≤ Y := sum_nonneg fun _ _ => Nat.cast_nonneg _
  let K := ⌈m+κ*Y⌉₊
  have hK : m + (κ-δ*β)*Y ≤ K :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hp'.le hβ)) hY) _).trans
      (Nat.le_ceil _)
  let z := Sum.elim (fun i => K*x i) y
  refine ⟨z,?_,?_⟩
  · rintro (i|j)
    · rw [Cost.couple,fromBlocks_mulVec,Sum.elim_inl,Pi.add_apply]
      have h₁ : ((fun j => (z j:ℝ)) ∘ Sum.inl) = (K:ℝ) • (fun i => (x i:ℝ)) := by
        funext u; simp [z]
      have h₂ : (of (fun (_:I) (_:J) => -(κ-δ*β)) *ᵥ ((fun j => (z j:ℝ)) ∘ Sum.inr)) i =
          -(κ-δ*β)*Y := by simp [mulVec,dotProduct,z,Y,← mul_sum]
      rw [h₁,mulVec_smul,Pi.smul_apply,smul_eq_mul,h₂]
      linarith [mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg (α:=ℝ) K)]
    · rw [Cost.couple,fromBlocks_mulVec,Sum.elim_inr,zero_mulVec,zero_add]
      exact hy j
  · rw [Fintype.sum_sum_type]
    simp only [z,Sum.elim_inl,Sum.elim_inr,Nat.cast_mul,← mul_sum]
    rw [pow_one] at sx
    exact step_size hm hk (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      ((mul_pos hm hd).trans hed).le hp' sx sy (Nat.ceil_lt_add_one (by positivity)).le hlimit

end Graviterra.Cost

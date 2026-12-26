module
public import TetraStereo.SynthesisRescale

@[expose] public section
/-! Graviterra · Two rational terminal rewards and arbitrary interior algebraic targets. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I : Type} [Fintype I] [Nonempty I] {G : Game I I}
  {u v : Mix I} {θ ε α : ℝ} {l b : ℚ}


omit [Nonempty I] in
theorem changed_control (G : Game I I) (l b : ℚ) {r : Row I I} {c : Col I I}
    (h : G.Control r c θ ε) :
    (changeRewards G l b).Control r c ((l:ℝ)+b*θ) ε := by
  refine ⟨h.nonneg,h.lt,fun a => ?_,fun a => ?_⟩
  · have hw := h.center a
    unfold joint at *
    simp only [changed_gap,mul_left_comm ((r a).p _ * (c a).p _) (b:ℝ),← mul_sum,hw,mul_zero]
  · exact h.bound a

structure TwoReward (G : Game I I) (u v : Mix I) (l b : ℚ) (α ε : ℝ) : Prop where
  terminal : ∀ i j, ¬ G.loop i j → G.reward i j = l ∨ G.reward i j = b
  strong : G.StrongValue α
  uniform : G.Uniform α
  discounted : G.Discounted α
  limit : G.Limit α
  converges : ∀ r c h, ∃ z, Tendsto (fun k => G.stage r c k h) atTop (𝓝 z)
  unique : Plays G α u v
  row_pos : ∀ i, 0 < u.p i
  col_pos : ∀ j, 0 < v.p j
  row_near : ∀ i, |(Fintype.card I:ℝ)*u.p i - 1| < ε
  col_near : ∀ i, |(Fintype.card I:ℝ)*v.p i - 1| < ε
  row_control : ∀ c, G.Control (fun _ => u) c α ε
  col_control : ∀ r, G.Control r (fun _ => v) α ε
  row_field : IntermediateField.adjoin ℚ (Set.range u.p) = ℚ⟮α⟯
  col_field : IntermediateField.adjoin ℚ (Set.range v.p) = ℚ⟮α⟯
  rank : (center G α).rank + 1 = Fintype.card I
  columns : ∀ j k, j ≠ k → ∃ i, ¬ G.loop i j ∧ G.reward i j = b ∧
                                    ¬ G.loop i k ∧ G.reward i k = l
  rows : ∀ i k, i ≠ k → ∃ j, ¬ G.loop i j ∧ G.reward i j = b ∧
                                 ¬ G.loop k j ∧ G.reward k j = l

theorem change (h : Realizes G u v θ ε) (he : 0 < ε) (hu : ε < 1) (hb : l < b) :
    TwoReward (changeRewards G l (b-l)) u v l b ((l:ℝ)+↑(b-l)*θ) ε := by
  obtain ⟨hx,hy⟩ := h.equations he hu
  obtain ⟨a,d⟩ := changed_eq l (b-l) hx hy
  have hv := strong ⟨u.p,v.p,a,d⟩
  obtain ⟨hr,hs⟩ := changed_secure h he hu l (b-l) (sub_pos.mpr hb).ne'
  obtain ⟨rc,cc⟩ := h.controls he hu
  refine ⟨?_,hv,hv.uniform,hv.discounted,has_limit hv,changed_limits h.binary _ _,hs,
    h.row_pos,h.col_pos,h.row_near,h.col_near,fun c => changed_control G _ _ (rc c),
    fun r => changed_control G _ _ (cc r),
    h.row_field.trans (changed_field _ _ (sub_pos.mpr hb).ne' _),
    h.col_field.trans (changed_field _ _ (sub_pos.mpr hb).ne' _),hr,?_,?_⟩
  · intro i j e
    rcases h.binary i j e with w|w <;> simp [changeRewards,w]
  · intro j k e
    obtain ⟨i,p,q,r,s⟩ := h.columns j k e
    exact ⟨i,p,by simp [changeRewards,q],r,by simp [changeRewards,s]⟩
  · intro i k e
    obtain ⟨j,p,q,r,s⟩ := h.rows i k e
    change G.reward i j = 1 at q
    change G.reward k j = 0 at s
    exact ⟨j,p,by simp [changeRewards,q],r,by simp [changeRewards,s]⟩

theorem two_reward_game (ha : IsAlgebraic ℚ α) (hl : l < α) (hb : α < b)
    (he : 0 < ε) (hu : ε < 1) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (T : Game J J)
      (x y : Mix J), TwoReward T x y l b α ε := by
  let θ := (α-l)/((b:ℝ)-l)
  have hbl : 0 < (b:ℝ)-l := sub_pos.mpr (hl.trans hb)
  have h0 : 0 < θ := div_pos (sub_pos.mpr hl) hbl
  have h1 : θ < 1 := (div_lt_one hbl).mpr (by linarith)
  have hi (q : ℚ) : IsIntegral ℚ (q:ℝ) := isIntegral_algebraMap
  have hθ : IsAlgebraic ℚ θ := by
    unfold θ
    rw [div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.mpr ((ha.isIntegral.sub (hi l)).mul
      (isAlgebraic_iff_isIntegral.mp (((hi b).sub (hi l)).isAlgebraic.inv)))
  obtain ⟨J,f,ne,T,x,y,h⟩ := binary_game hθ h0 h1 he hu
  have eq : (l:ℝ) + ↑(b-l)*θ = α := by
    rw [Rat.cast_sub,show θ = _ from rfl,mul_div_cancel₀ _ hbl.ne',add_sub_cancel]
  exact ⟨J,f,ne,changeRewards T l (b-l),x,y,eq ▸ change h he hu (by exact_mod_cast (hl.trans hb) : l < b)⟩

end Graviterra.Absorption.Binary

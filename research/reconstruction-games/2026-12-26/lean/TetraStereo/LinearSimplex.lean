module
public import TetraStereo.LinearLimit
public import TetraStereo.IsolationPacking
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Filter Topology
variable {d k : ℕ} {x : Word d} {g : Gaps d k}


/-- Failure of the ordinal test rules out the optimal exponent uniformly
over all magnitudes preserving the prescribed strict comparisons. -/
theorem ordinal_gap {u : Gaps d k} {B : ℤ} {H : ℕ} (h : isolates u x B)
    (hs : respects g u) (hg : bounded u H) (hd : 0 < d)
    (hb : size x+d ≤ B) (no : ¬EqTest g x) :
    B^(d+1) ≤ (size x+d)^(d+1) * (factor x:ℤ)^k * (H:ℤ)^k := by
  apply strict_power_gap h hg hd hb
  rintro ⟨A,w,hw,hb',hr,he⟩
  exact no ⟨A,w,hw,hb',hr,fun i a b e => he _ _ _ (hs i a b e)⟩

def closedWin (F : RealGaps d k) (w : RealWord d) :=
  (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ a, 0 ≤ act (F a) w

theorem only_normal {F : RealGaps d k} (hx : ∀ i, 0 ≤ x i) (hp : 0 < x none)
    (feas : ∀ a, 0 ≤ act (F a) (liftW x)) :
    (∀ z, cone x z → z ≠ 0 → ∃ a, act (F a) (liftW x) = 0 ∧ act (F a) z < 0) ↔
    ∀ w, closedWin F w ↔ w = fun i => liftW x i / ∑ j, liftW x j := by
  have pos : 0 < liftW x none := by unfold liftW; exact_mod_cast hp
  have nn (i) : 0 ≤ liftW x i := by unfold liftW; exact_mod_cast hx i
  have su : 0 < ∑ i, liftW x i := sum_pos' (fun i _ => nn _) ⟨none,mem_univ _,pos⟩
  have norm (v : RealWord d) (hv : ∀ i, 0 ≤ v i) (hs : 0 < ∑ i, v i)
      (hw : ∀ a, 0 ≤ act (F a) v) :
      closedWin F (fun i => v i / ∑ j, v j) := by
    refine ⟨fun i => div_nonneg (hv _) hs.le, by rw [←sum_div,div_self hs.ne'], ?_⟩
    intro a
    simp only [act,← mul_div_assoc,← sum_div]
    exact div_nonneg (hw a) hs.le
  constructor
  · intro test w
    refine ⟨?_,fun e => e.symm ▸ norm _ nn su feas⟩
    rintro ⟨hw,mass,win⟩
    let c := w none / liftW x none
    let z i := w i - c * liftW x i
    have hc : cone x z := by
      refine ⟨by simp [z,c,div_mul_cancel₀ _ pos.ne'],?_⟩
      intro i hi
      simpa [z,liftW,hi] using hw i
    have zero : z = 0 := by
      by_contra bad
      obtain ⟨a,e,lt⟩ := test z hc bad
      have eq : act (F a) z = act (F a) w - c * act (F a) (liftW x) := by
        simp only [act,z,mul_sub,sum_sub_distrib,mul_sum,← mul_assoc]
        simp only [mul_comm _ c]
      rw [eq,e,mul_zero,sub_zero] at lt
      exact (win a).not_gt lt
    have eq (i) : w i = c * liftW x i := sub_eq_zero.mp (congrFun zero i)
    rw [show w = _ from funext eq,← mul_sum] at mass
    funext i
    rw [eq,eq_div_iff su.ne']
    linear_combination liftW x i * mass
  · intro he z hz hne
    by_contra! all
    let v (t : ℝ) i := t * liftW x i + z i
    have aux (r s : ℝ) (hr : 0 ≤ r) (hs : r = 0 → 0 ≤ s) :
        ∀ᶠ t : ℝ in atTop, 0 ≤ t*r+s := by
      rcases hr.eq_or_lt with h|h
      · simp [← h,hs h.symm]
      exact ((tendsto_id.atTop_mul_const h).atTop_add (tendsto_const_nhds (x:=s))).eventually (eventually_ge_atTop _)
    have hv : ∀ᶠ t in atTop, ∀ i, 0 ≤ v t i :=
      eventually_all.mpr fun i => aux _ _ (nn i) (fun e => hz.2 _ (by simpa [liftW] using e))
    have hw : ∀ᶠ t in atTop, ∀ a, 0 ≤ act (F a) (v t) := by
      apply eventually_all.mpr
      intro a
      filter_upwards [aux _ _ (feas a) (all a)] with t ht
      simpa only [act,v,mul_add,sum_add_distrib,mul_sum,←mul_assoc,mul_comm _ t] using ht
    obtain ⟨t,h1,h2,ht⟩ := (hv.and (hw.and (eventually_gt_atTop 0))).exists
    have hs : 0 < ∑ i, v t i := sum_pos' (fun i _ => h1 _) ⟨none,mem_univ _,by
      simpa [v,hz.1] using mul_pos ht pos⟩
    have H := (he _).mp (norm _ h1 hs h2)
    have hi i := (div_eq_div_iff hs.ne' su.ne').mp (congrFun H i)
    have e := hi none
    simp only [v,hz.1,add_zero] at e
    have es : t*(∑ i, liftW x i) = ∑ i, v t i := mul_left_cancel₀ pos.ne' (by linarith)
    apply hne
    funext i
    have hh := hi i
    rw [←es] at hh
    unfold v at hh
    exact (mul_eq_zero.mp (show z i * (∑ j, liftW x j) = 0 by linarith)).resolve_right su.ne'
end Graviterra.Isolation

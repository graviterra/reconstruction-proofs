module
public import TetraStereo.AsymptoticMargins
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I]

/-- Recovery sequence for every exact profile, with the algebraic-degree rate.
The target may lie on any boundary of the limiting program. -/
theorem recover (hr : 0 < r) (ha : IsAlgebraic ℚ r) (pf : Profile P N r M 0 n S y) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ η : ℝ, 0 < δ → δ ≤ η*η^((minpoly ℚ r).natDegree-1) →
      0 < η → η ≤ 1 →
      ∃ x, IntegralCounts x ∧ Wins P N (r-δ) S x ∧
        ∀ j, |δ^n*x j-y j| ≤ C*η := by
  induction n generalizing S y with
  | zero =>
    rw [Profile] at pf
    have h : IntegralCounts y := by
      intro j;obtain ⟨k,_,e⟩ := pf.1 j;exact ⟨k,e⟩
    refine ⟨1,one_pos,fun δ η hd _ hp _ => ⟨y,h,
      ⟨positive_of_counts h,fun i hi => ?_⟩,fun j => by simp [hp.le]⟩⟩
    exact le_trans (by simpa using pf.2 i hi)
      (score_mono (sub_le_self _ hd.le) (positive_of_counts h) i)
  | succ n ih =>
    rw [Profile] at pf
    obtain ⟨nn,hm,v,nv,pv,law⟩ := pf
    have ok : OK P N r S y := ⟨nn,fun i hi => by simpa using hm i hi⟩
    obtain ⟨E,ep,child⟩ := ih pv
    obtain ⟨C,cp,lift⟩ := block_lift ha law
    let T := C + ((∑ j, v j) + E)
    have tp : 0 ≤ T := add_nonneg cp.le (add_nonneg (sum_nonneg fun j _ => nv j) ep.le)
    let W := max C (max (size (rowGap P N r)*T+1)
      (C + size (rowGap P N r)*E + size (drain P N)*T + 1))
    have cw : C ≤ W := le_max_left _ _
    have fw : size (rowGap P N r)*T + 1 ≤ W := (le_max_left _ _).trans (le_max_right _ _)
    have lw : C + size (rowGap P N r)*E + size (drain P N)*T + 1 ≤ W :=
      (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨w,ow,wide,fg,lg⟩ := interior P N hr S W (cp.trans_le cw)
    let D := ∑ j, w j
    have dp : 0 ≤ D := sum_nonneg fun j _ => ow.1 j
    refine ⟨T+D+1,by positivity,fun δ η hd he hp hu => ?_⟩
    have dle := he.trans (mul_le_of_le_one_right hp.le (pow_le_one₀ hp.le hu))
    obtain ⟨z,inz,wz,later⟩ := child _ _ hd he hp hu
    have wide' (j) (hj : untouched P N r S j) (a : used (block P N r S) j) :
        C*η ≤ (y+η • w) j := by
      rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm C]
      exact (mul_le_mul_of_nonneg_left (cw.trans (wide j hj a)) hp.le).trans
        (le_add_of_nonneg_left (nn j))
    obtain ⟨x,inx,ne,lo,off⟩ := lift _ _ hd he hp hu _ (ok_sum η hp.le ok ow) wide'
    have close (j) : |δ^(n+1)*(x+z) j - (y + η • w) j| ≤ T*η := by
      rw [Pi.add_apply,mul_add,show T*η = C*η + ((∑ j, v j) + E)*η by unfold T;ring]
      exact near_sum (ne j) (child_size hd dle hu ep.le wz.1 nv later j)
    have nat := NaturalPlus inx inz
    refine ⟨_,nat,⟨positive_of_counts nat,fun i hi => ?_⟩,fun j => ?_⟩
    · by_cases hb : i ∈ blocked P N r S
      · by_cases hl : i ∈ chargedSet P N r S
        · have l := lo i hl
          rw [shortfall,ite_eq_left hl] at l
          exact charge_margin hd dle hu tp ep.le lw (lg i hl) close later l
        have him : i ∈ rest P N r S := ⟨hb,hl⟩
        rw [score_plus,off _ i him,zero_add];exact wz.2 i him
      exact free_margin hd dle hu tp fw (positive_of_counts nat) (ok.2 i hi) (fg i hi hb) close
    have q := close j
    rw [Pi.add_apply y,Pi.smul_apply,smul_eq_mul] at q
    have we : |η*w j| ≤ D*η := by
      rw [abs_of_nonneg (mul_nonneg hp.le (ow.1 j)),mul_comm]
      exact mul_le_mul_of_nonneg_right
        (single_le_sum (fun j _ => ow.1 j) (mem_univ j)) hp.le
    exact abs_le.mpr ⟨by linarith [(abs_le.mp q).1,(abs_le.mp we).1],
      by linarith [(abs_le.mp q).2,(abs_le.mp we).2]⟩


end Graviterra.Capped.Peel

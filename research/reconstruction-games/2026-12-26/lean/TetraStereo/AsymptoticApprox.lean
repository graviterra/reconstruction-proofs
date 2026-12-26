module
public import TetraStereo.AsymptoticRestrict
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

omit [Fintype I] in
theorem fit_mono {A : I → J → ℝ} {b : I → ℝ} {m : ℕ} (le : m ≤ M) (h : Fit A m b) :
    Fit A M b := by
  obtain ⟨z,hz,a,⟨bnd,cl⟩,eq⟩ := h
  refine ⟨z,fun j => ?_,a,⟨fun i => (bnd i).trans (Nat.cast_le.mpr le),cl⟩,eq⟩
  obtain ⟨k,hk,e⟩ := hz j
  exact ⟨k,hk.trans le,e⟩

theorem Run.approx (hr : 0 < r) (H : Run P N r S n) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᶠ M : ℕ in atTop, ∀ (τ t : ℝ), t < r → (M:ℝ)*(r-t) ≤ τ →
      ∀ x, IntegralCounts x → Wins P N t S x → (r-t)^n * (∑ j, x j) ≤ T →
      Profile P N r M τ n S ((r-t)^n • x) := by
  obtain ⟨p,hp⟩ := exists_nat_gt T
  induction H generalizing T p with
  | @stop S _ =>
    filter_upwards [eventually_ge_atTop p] with M hM
    intro τ t lt hτ x hx win bd
    have le := hp.le.trans (Nat.cast_le.mpr hM)
    have tau := (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr lt.le)).trans hτ
    rw [Profile]
    refine ⟨?_,fun i hi => scaled_margin lt.le win bd tau hi⟩
    intro j
    obtain ⟨k,e⟩ := hx j
    simp only [pow_zero,one_smul,one_mul] at bd ⊢
    refine ⟨k,Nat.cast_le (α:=ℝ) |>.mp ?_,e⟩
    rw [← e]
    exact (single_le_sum (fun j _ => win.1 j) (mem_univ j)).trans (bd.trans le)
  | @next S n _ _ ih =>
    obtain ⟨C,hc,con⟩ := contraction P N r S
    have cp := mul_nonneg hc.le hT
    obtain ⟨q,hq⟩ := exists_nat_gt (C*T)
    obtain ⟨m,fit⟩ := bounded_fit (block P N r S) block_inert (T + C*T) (add_nonneg hT cp)
    filter_upwards [eventually_ge_atTop p,eventually_ge_atTop m,ih (C*T) cp q hq]
      with M hM hm child
    intro τ t lt hτ x hx win bd
    have le := hp.le.trans (Nat.cast_le.mpr hM)
    have d := sub_nonneg.mpr lt.le
    have tau := (mul_le_mul_of_nonneg_right le d).trans hτ
    have zv := future_win (r:=r) win
    have vz : (r-t)^n * (∑ j, future P N r S x j) ≤ C*T := by
      rw [future_sum]
      calc
        _ ≤ (r-t)^n * (C*((r-t)*mass P N S x)) :=
          mul_le_mul_of_nonneg_left (con _ lt.le _ win) (pow_nonneg d _)
        _ = C * ((r-t)^(n+1)*mass P N S x) := by ring
        _ ≤ C*T := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (mass_le win.1) (pow_nonneg d _)).trans bd) hc.le
    rw [Profile]
    refine ⟨fun j => mul_nonneg (pow_nonneg d _) (win.1 j),
      fun i hi => scaled_margin lt.le win bd tau hi,_,fun j =>
      mul_nonneg (pow_nonneg d n) (zv.1 j),
      child _ _ lt hτ _ (future_integral hx) zv vz,?_⟩
    have lower := scaled_shortfall lt.le win n
    unfold Correct;split
    next hn =>
      subst n
      simp only [pow_zero,one_smul,one_mul] at lower vz ⊢
      choose z hz using hx
      refine fit_mono hm (fit z _ (fun i => ?_) (fun i => ?_))
      · unfold shortfall
        split
        · have nn (j) : 0 ≤ ((r-t)^(0+1) • x) j := mul_nonneg (pow_nonneg d _) (win.1 j)
          have b1 := drain_ceiling (P:=P) (N:=N) nn i
          rw [total_scale] at b1
          have b2 := score_ceiling (P:=P) (N:=N) hr.le zv.1 i
          simp only [need,↓reduceIte]
          linarith
        linarith
      · simpa only [←funext hz] using lower i
    exact ⟨_,fun j => mul_nonneg (pow_nonneg d _) (win.1 j),lower⟩


end Graviterra.Capped.Peel

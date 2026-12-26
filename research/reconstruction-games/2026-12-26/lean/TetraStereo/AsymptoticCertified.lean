module
public import TetraStereo.AsymptoticCutoff
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}

variable [Fintype I] {T : ℕ}

theorem Cutoff.sound (hr : 0 < r) (cert : Cutoff P N r M n S T)
    (lt : t < r) (hτ : (M:ℝ)*(r-t) ≤ τ)
    (hx : IntegralCounts x) (win : Wins P N t S x) (bd : (r-t)^n * (∑ j, x j) ≤ T) :
    Profile P N r M τ n S ((r-t)^n • x) := by
  induction n generalizing S T x with
  | zero =>
    rw [Cutoff] at cert
    have le : (T:ℝ) ≤ M := Nat.cast_le.mpr cert
    have tau := (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr lt.le)).trans hτ
    rw [Profile]
    refine ⟨?_,fun i hi => scaled_margin lt.le win bd tau hi⟩
    intro j
    obtain ⟨k,e⟩ := hx j
    simp only [pow_zero,one_smul,one_mul] at bd ⊢
    refine ⟨k,Nat.cast_le (α:=ℝ) |>.mp ?_,e⟩
    rw [← e]
    exact (single_le_sum (fun j _ => win.1 j) (mem_univ j)).trans (bd.trans le)
  | succ n ih =>
    rw [Cutoff] at cert
    obtain ⟨mt,U,_,tr,cap,child⟩ := cert
    have le : (T:ℝ) ≤ M := Nat.cast_le.mpr mt
    have d := sub_nonneg.mpr lt.le
    have tau := (mul_le_mul_of_nonneg_right le d).trans hτ
    have zv := future_win (r:=r) win
    have vz := tr.sound lt win bd
    have fit := cap.sound (by positivity)
    rw [Profile]
    refine ⟨fun j => mul_nonneg (pow_nonneg d _) (win.1 j),
      fun i hi => scaled_margin lt.le win bd tau hi,_,fun j =>
      mul_nonneg (pow_nonneg d n) (zv.1 j),
      ih child (future_integral hx) zv vz,?_⟩
    have lower := scaled_shortfall lt.le win n
    unfold Correct;split
    next hn =>
      subst n
      simp only [pow_zero,one_smul,one_mul] at lower vz ⊢
      choose z hz using hx
      refine fit z _ (fun i => ?_) (fun i => ?_)
      · unfold shortfall
        split
        · have nn (j) : 0 ≤ ((r-t)^(0+1) • x) j := mul_nonneg (pow_nonneg d _) (win.1 j)
          have b1 := drain_ceiling (P:=P) (N:=N) nn i
          rw [total_scale] at b1
          have b2 := score_ceiling (P:=P) (N:=N) hr.le zv.1 i
          simp only [need,↓reduceIte]
          linarith
        exact neg_nonpos.mpr (by positivity)
      · simpa only [←funext hz] using lower i
    exact ⟨_,fun j => mul_nonneg (pow_nonneg d _) (win.1 j),lower⟩




end Graviterra.Capped.Peel

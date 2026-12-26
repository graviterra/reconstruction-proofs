module
public import TetraStereo.AsymptoticProfile
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


theorem eval_scale (A : I → J → ℝ) (x : J → ℝ) (a : ℝ) (i) :
    evalR A (a • x) i = a * evalR A x i := by
  simp [evalR,mul_sum,mul_left_comm a]

theorem total_scale (a : ℝ) (x : J → ℝ) :
    (∑ j, (a • x) j) = a * ∑ j, x j := by simp [mul_sum]

theorem score_ceiling (ht : 0 ≤ t) (hx : ∀ j, 0 ≤ x j) (i : I) :
    score P N t x i ≤ ∑ j, x j := by
  refine sum_le_sum fun j _ => mul_le_of_le_one_right (hx j) ?_
  unfold rowGap;split_ifs <;> linarith

theorem drain_ceiling (hx : ∀ j, 0 ≤ x j) (i : I) :
    evalR (drain P N) x i ≤ ∑ j, x j := by
  rw [eval_flip];refine sum_le_sum fun j _ => mul_le_of_le_one_right (hx j) ?_
  unfold drain;split_ifs <;> norm_num

theorem scaled_margin {T : ℝ} (ht : t ≤ r) (win : Wins P N t S x)
    (bd : (r-t)^n * (∑ j, x j) ≤ T) (htau : T*(r-t) ≤ τ) (hi : i ∈ S) :
    need n - τ ≤ score P N r ((r-t)^n • x) i := by
  have hp := sub_nonneg.mpr ht
  have h := (win.2 i hi).trans (score_bound ht win.1 hi)
  have h1 := mul_le_mul_of_nonneg_left h (pow_nonneg hp n)
  have h2 := (mul_le_mul_of_nonneg_left (mass_le (P:=P) (N:=N) (S:=S) win.1)
    (pow_nonneg hp n)).trans bd
  have h3 : need n ≤ (r-t)^n := by unfold need;split;subst n;simp;exact pow_nonneg hp _
  rw [score_scale]
  linarith [le_trans (mul_le_mul_of_nonneg_right h2 hp) htau]

theorem scaled_shortfall (ht : t ≤ r) (win : Wins P N t S x) (n : ℕ) (i : I) :
    shortfall P N r S n ((r-t)^(n+1) • x) ((r-t)^n • future P N r S x) i ≤
      evalR (block P N r S) ((r-t)^n • x) i := by
  by_cases hi : i ∈ chargedSet P N r S
  · rw [eval_scale,block_score x hi,shortfall,ite_eq_left hi,eval_scale,score_scale,pow_succ]
    have h := win.2 i hi.1.1
    rw [score_time (r:=r)] at h
    have e : score P N r (own P N r S x) i + score P N r (future P N r S x) i =
        score P N r x i := by rw [← score_plus,disjoin]
    rw [←e] at h
    have hp := pow_nonneg (sub_nonneg.mpr ht) n
    have h3 : need n ≤ (r-t)^n := by unfold need;split;subst n;simp;exact hp
    linarith [mul_le_mul_of_nonneg_left h hp]
  rw [shortfall,ite_eq_right hi,off_score _ hi]

theorem future_sum (x : J → ℝ) :
    (∑ j, future P N r S x j) = mass P N (rest P N r S) x := by
  refine sum_congr rfl fun j _ => ?_
  unfold future untouched hit; split_ifs <;> simp_all

theorem future_win (win : Wins P N t S x) : Wins P N t (rest P N r S) (future P N r S x) := by
  refine ⟨fun j => by unfold future;split;exact le_rfl;exact win.1 _,fun i hi => ?_⟩
  have g := win.2 i hi.1.1
  rwa [← disjoin (P:=P) (N:=N) (r:=r) (S:=S) x,score_plus,score_own x hi,zero_add] at g

def IntegralCounts (x : J → ℝ) := ∀ j, ∃ k : ℕ, x j = k

theorem future_integral (h : IntegralCounts x) : IntegralCounts (future P N r S x) := by
  intro j
  unfold future
  split
  · exact ⟨0,by simp⟩
  exact h _


end Graviterra.Capped.Peel

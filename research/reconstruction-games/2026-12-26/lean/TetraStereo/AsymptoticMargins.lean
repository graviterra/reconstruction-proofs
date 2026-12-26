module
public import TetraStereo.AsymptoticLocal
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


theorem power_margin {δ η : ℝ} (hd : 0 < δ) (he : δ ≤ η) (hu : η ≤ 1) (n : ℕ) :
    δ^n ≤ need n + η := by
  cases n with
  | zero => simp [need,hd.le.trans he]
  | succ n =>
    simp only [need,Nat.succ_ne_zero,↓reduceIte,zero_add]
    exact (pow_le_pow_of_le_one hd.le (he.trans hu) (Nat.succ_le_succ (Nat.zero_le n))).trans
      (by simpa using he)

variable [Fintype I] {δ η T C E W : ℝ} {w z v : J → ℝ}

theorem free_margin (hd : 0 < δ) (he : δ ≤ η) (hu : η ≤ 1)
    (ht : 0 ≤ T) (big : size (rowGap P N r)*T + 1 ≤ W)
    (nn : ∀ j, 0 ≤ x j) (ok : 0 ≤ score P N r y i) (slack : W ≤ score P N r w i)
    (near : ∀ j, |δ^(n+1)*x j - (y + η • w) j| ≤ T*η) :
    1 ≤ score P N (r-δ) x i := by
  have err := score_near (P:=P) (N:=N) (r:=r) (x:=δ^(n+1) • x) (y:=y+η • w)
    (mul_nonneg ht (hd.le.trans he)) near i
  rw [score_scale,score_add] at err
  have b : δ^(n+1) ≤ η :=
    (pow_le_pow_of_le_one hd.le (he.trans hu) (Nat.succ_le_succ (Nat.zero_le n))).trans
      (by simpa using he)
  refine le_trans ?_ (score_mono (sub_le_self _ hd.le) nn i)
  apply (mul_le_mul_iff_right₀ (pow_pos hd (n+1))).mp
  linarith [(neg_le_abs _).trans err,mul_le_mul_of_nonneg_right (big.trans slack) (hd.le.trans he)]

theorem charge_margin (hd : 0 < δ) (he : δ ≤ η) (hu : η ≤ 1)
    (ht : 0 ≤ T) (ep : 0 ≤ E)
    (big : C + size (rowGap P N r)*E + size (drain P N)*T + 1 ≤ W)
    (slack : W ≤ evalR (drain P N) w i)
    (near : ∀ j, |δ^(n+1)*(x+z) j - (y + η • w) j| ≤ T*η)
    (later : ∀ j, |δ^n*z j - v j| ≤ E*η)
    (lo : need n - evalR (drain P N) y i - score P N r v i ≤ δ^n*score P N r x i+C*η) :
    1 ≤ score P N (r-δ) (x+z) i := by
  have hp := hd.le.trans he
  have leak := eval_near (drain P N) (x:=δ^(n+1) • (x+z)) (y:=y + η • w)
    (mul_nonneg ht hp) near i
  rw [eval_scale,eval_plus (drain P N) y,eval_scale] at leak
  have err := score_near (P:=P) (N:=N) (r:=r) (x:=δ^n • z) (y:=v)
    (mul_nonneg ep hp) later i
  rw [score_scale] at err
  rw [score_time (r:=r),score_plus,sub_sub_cancel]
  apply (mul_le_mul_iff_right₀ (pow_pos hd n)).mp
  rw [pow_succ] at leak
  linarith only [lo,(neg_le_abs _).trans err,(neg_le_abs _).trans leak,
    mul_le_mul_of_nonneg_right (big.trans slack) hp,power_margin hd he hu n]


end Graviterra.Capped.Peel

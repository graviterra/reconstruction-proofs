module
public import TetraStereo.IsolationSeparation
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Graviterra.Absorption
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}
abbrev Idx (d : ℕ) := Option (Fin d)


theorem mass_bound (h : isolates g x B) (hd : 0 < d) (hg : bounded g H)
    (hr : 0 < R) (hb : (R:ℤ)*(size x + d) ≤ B) :
    ∃ u : Mix (Idx k), ∀ i, (R:ℝ)*(∑ a, u.p a * g a i) ≤ (d+1:ℝ)*H := by
  have hx : 1 ≤ size x := by
    have := sum_pos (s:=univ) (fun i _ => h.pos i) univ_nonempty
    unfold size;omega
  have rb : R + (1:ℤ) ≤ B := by
    have hp : (1:ℤ) ≤ d := by omega
    nlinarith
  let T := ((d:ℝ)+1)*H
  rcases Game.alternative (fun (i : Idx d) (a : Idx k) => (R:ℝ)*g a i - T) with
    ⟨y,hy⟩|⟨u,hu⟩
  · let w (b : ℤ) (i : Idx d) := ⌊(R:ℝ)*y.p i⌋ + if i = none then b else 0
    have win' (b : ℤ) (hb' : b=0 ∨ b=1) : ray x (w b) := by
      have hw (i) : 0 ≤ w b i :=
        add_nonneg (Int.floor_nonneg.mpr (mul_nonneg (by positivity) (y.nonneg i))) (by split <;> omega)
      have low (a) : T < ∑ i, (R:ℝ)*y.p i*g a i := by
        have e := hy a
        simp only [mul_sub,sum_sub_distrib,← sum_mul,y.prob,one_mul,sub_pos] at e
        simpa only [mul_assoc,mul_left_comm (R:ℝ)] using e
      have hit : win g (w b) := by
        intro a
        have he : (∑ i, (R:ℝ)*y.p i*g a i) ≤ score (g a) (w b) + T := by
          have ec : T = ∑ _ : Idx d, (H:ℝ) := by simp [Idx,T]
          rw [ec,score,Int.cast_sum,← sum_add_distrib]
          apply sum_le_sum
          intro i _
          let v := (R:ℝ)*y.p i
          have hv : |v - w b i| ≤ 1 := by
            have h₁ := Int.floor_le v
            have h₂ := Int.lt_floor_add_one v
            unfold w
            change |v - ((⌊v⌋ + if i = none then b else 0 : ℤ):ℝ)| ≤ 1
            rw [Int.cast_add,abs_le]
            rcases hb' with rfl|rfl <;> split <;> push_cast <;> constructor <;> linarith
          have hh : |(g a i:ℝ)| ≤ H := by exact_mod_cast hg a i
          have e := mul_le_mul hv hh (abs_nonneg _) zero_le_one
          rw [← abs_mul,one_mul] at e
          rw [Int.cast_mul]
          exact (by unfold v at e;linarith [(abs_le.mp e).2])
        have ee : (0:ℝ) < score (g a) (w b) := by linarith [low a]
        exact_mod_cast ee
      have ww : valid B (w b) := by
        refine ⟨hw,?_,?_⟩
        · apply sum_pos' (fun i _ => hw i)
          by_contra! no
          have em (i) : w b i = 0 := (no i (mem_univ _)).antisymm (hw i)
          have := hit none
          simp [score,em] at this
        · have cap : (∑ i, ⌊(R:ℝ)*y.p i⌋) ≤ (R:ℤ) := by
            have ee := sum_le_sum (s:=univ) (fun i _ => Int.floor_le ((R:ℝ)*y.p i))
            rw [← mul_sum,y.prob,mul_one] at ee
            exact_mod_cast ee
          simp [size,w,sum_add_distrib]
          simp [Idx] at cap
          omega
      exact (h.test _ ww).mp hit
    have e := win' 0 (.inl rfl) ⟨0,hd⟩
    have e' := win' 1 (.inr rfl) ⟨0,hd⟩
    simp only [w,reduceCtorEq,ite_false,ite_true,add_zero,add_mul,one_mul] at e e'
    exfalso
    linarith [h.pos (some ⟨0,hd⟩)]
  · refine ⟨u,fun i => ?_⟩
    have e := hu i
    simp only [mul_sub,sum_sub_distrib,← sum_mul,u.prob,one_mul,sub_nonpos] at e
    rw [mul_sum]
    simpa only [mul_left_comm (R:ℝ)] using e

/-- A one-sided bound extends to an absolute one by testing the fixed word. -/
theorem two_sided (h : isolates g x B) (v : Idx k → ℝ) (hv : ∀ a, 0 ≤ v a)
    {T : ℝ} (ht : 0 ≤ T) (cap : ∀ i, (R:ℝ)*(∑ a, v a * g a i) ≤ T) (j : Idx d) :
    |(R:ℝ)*(∑ a, v a * g a j)| ≤ ((size x:ℝ)+1)*T := by
  have xx (i) : 1 ≤ (x i:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ x i from h.pos i)
  have sz : 0 ≤ (size x:ℝ) := by
    exact_mod_cast (show 0 ≤ size x from sum_nonneg fun i _ => (h.pos i).le)
  let f i := (R:ℝ)*(∑ a, v a * g a i)
  have pos : 0 ≤ ∑ i, f i * (x i:ℝ) := by
    simp only [f,mul_assoc,sum_mul,← mul_sum]
    apply mul_nonneg (by positivity)
    rw [sum_comm]
    refine sum_nonneg fun a _ => ?_
    rw [← mul_sum]
    apply mul_nonneg (hv _)
    have hx : (0:ℤ) ≤ score (g a) x := le_trans zero_le_one (h.center a)
    unfold score at hx
    exact_mod_cast hx
  have small := single_le_sum (f:=fun i => (T-f i)*(x i:ℝ))
    (fun i _ => mul_nonneg (sub_nonneg.mpr (cap i)) (zero_le_one.trans (xx i))) (mem_univ j)
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at small
  have s : ∑ i, (x i:ℝ) = size x := by simp [size]
  rw [s] at small
  have one := le_mul_of_one_le_right (show 0 ≤ T-f j from sub_nonneg.mpr (cap j)) (xx j)
  change |f j| ≤ _
  rw [abs_le]
  constructor <;> nlinarith [show f j ≤ T from cap j]

end Graviterra.Isolation

module
public import TetraStereo.AsymptoticLayer
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}


private theorem size_step {d c b r T M : ℝ} {n : ℕ} (hd : 0 < d) (hu : d ≤ 1)
    (hr : 0 < r) (hT : 0 ≤ T) (ht : d^n*T ≤ c) (hb : 0 ≤ b)
    (h : M = T + ((1+r*T)/d)*b) :
    d^(n+1)*M ≤ c + (1+r*c)*b := by
  rw [h,mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hd.le hu (Nat.le_succ n)) hT).trans ht) ?_
  rw [pow_succ,←mul_assoc, mul_assoc (d^n), mul_div_cancel₀ _ hd.ne']
  refine mul_le_mul_of_nonneg_right ?_ hb
  rw [mul_add,mul_one,mul_left_comm]
  exact add_le_add (pow_le_one₀ hd.le hu) (mul_le_mul_of_nonneg_left ht hr.le)

variable [Fintype I] {n : ℕ}

theorem Run.upper (hr : 0 < r) (H : Run P N r S n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t → t < r → r-t ≤ 1 →
      ∃ x, Wins P N t S x ∧ (r-t)^n*(∑ j, x j) ≤ C := by
  induction H with
  | @stop S hem =>
    obtain ⟨x,hx,h⟩ := free P N r S
    obtain ⟨y,ok,hit⟩ := scale_rows x hx S r 1 one_pos (fun i hi => h i hi (by simp [hem]))
    have h0 := sum_nonneg (s:=univ) fun j _ => ok.1 j
    refine ⟨(∑ j, y j)+1,by positivity,fun t _ lt _ => ⟨y,⟨ok.1,fun i hi =>
      (hit i hi).trans (score_mono lt.le ok.1 i)⟩,by simp⟩⟩
  | @next S n _ h ih =>
    obtain ⟨C,hC,prev⟩ := ih
    obtain ⟨w,ok,gain⟩ := served P N hr S
    have nn := sum_nonneg (s:=univ) fun j _ => ok.1 j
    refine ⟨C+(1+r*C)*(∑ j,w j),by positivity,fun t ht lt le => ?_⟩
    obtain ⟨x,hx,b⟩ := prev t ht lt le
    refine ⟨_,extension hr ht lt ok (gain t ht lt.le) hx,
      size_step (sub_pos.mpr lt) le hr (sum_nonneg fun j _ => hx.1 j) b nn ?_⟩
    simp [sum_add_distrib,←mul_sum]

theorem Run.lower (H : Run P N r S n) (h : 0 < n) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, t < r → ∀ x, Wins P N t S x →
      c ≤ (r-t)^n * mass P N S x := by
  induction H with
  | stop => omega
  | @next S n ne _ ih =>
    rcases Nat.eq_zero_or_pos n with hn|hn
    · subst n
      exact ⟨1,one_pos,fun t ht x hw => by simpa using last_lower ne ht.le hw⟩
    obtain ⟨c,hc,H⟩ := ih hn
    obtain ⟨C,hC,hh⟩ := contraction P N r S
    refine ⟨c/C,div_pos hc hC,fun t ht x hw => ?_⟩
    have small := H t ht x ⟨hw.1,fun i hi => hw.2 i hi.1.1⟩
    apply (div_le_iff₀ hC).mpr
    refine (small.trans (mul_le_mul_of_nonneg_left (hh t ht.le x hw)
      (pow_nonneg (sub_nonneg.mpr ht.le) n))).trans ?_
    rw [pow_succ];exact le_of_eq (by ring)

/-- The observed charged-round count is exactly the polynomial order for
every finite table. This theorem uses integer words in both inequalities. -/
theorem Run.integral (hr : 0 < r) (H : Run P N r Set.univ n) (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t, 0 ≤ t → t < r → r-t ≤ 1 →
      (∀ k, Feasible Set.univ (rowGap P N t) (fun _ => 1) k → c ≤ (r-t)^n * k) ∧
      ∃ k, Feasible Set.univ (rowGap P N t) (fun _ => 1) k ∧ (r-t)^n * k ≤ C := by
  obtain ⟨c,hc,lo⟩ := H.lower hn
  obtain ⟨C,hC,up⟩ := H.upper hr
  let R := 1 + (Fintype.card J:ℝ)
  have hR : 0 < R := by unfold R;positivity
  refine ⟨c,R*C,hc,mul_pos hR hC,fun t ht lt le => ⟨?_,?_⟩⟩
  · rintro k ⟨x,hx,hw⟩
    have nn (j) : 0 ≤ (x j:ℝ) := Nat.cast_nonneg _
    refine (lo t lt _ ⟨nn,hw⟩).trans (mul_le_mul_of_nonneg_left
      ((mass_le nn).trans ?_) (pow_nonneg (sub_nonneg.mpr lt.le) _))
    exact_mod_cast hx
  obtain ⟨x,ok,b⟩ := up t ht lt le
  have slack (i) : R ≤ ∑ j, (R*x j) * rowGap P N t i j := by
    simpa [score,mul_sum,mul_assoc] using
      mul_le_mul_of_nonneg_left (ok.2 i trivial) hR.le
  obtain ⟨k,win,hk⟩ := rounding ht _ (fun j => mul_nonneg hR.le (ok.1 j)) slack
  refine ⟨k,win,(mul_le_mul_of_nonneg_left hk (pow_nonneg (sub_nonneg.mpr lt.le) _)).trans ?_⟩
  rw [←mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left b hR.le

end Graviterra.Capped.Peel

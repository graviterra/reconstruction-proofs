module
public import TetraStereo.AsymptoticInterior
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {b : I → ℝ}

theorem block_lift (ha : IsAlgebraic ℚ r) (law : Correct (block P N r S) M n b) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ η : ℝ, 0 < δ → δ ≤ η*η^((minpoly ℚ r).natDegree-1) →
      0 < η → η ≤ 1 → ∀ u, OK P N r S u →
      (∀ j, untouched P N r S j → used (block P N r S) j → C*η ≤ u j) →
      ∃ x, IntegralCounts x ∧ (∀ j, |δ^(n+1)*x j - u j| ≤ C*η) ∧
        (∀ i ∈ chargedSet P N r S, b i ≤ δ^n * score P N r x i + C*η) ∧
        ∀ t, ∀ i ∈ rest P N r S, score P N t x i = 0 := by
  obtain ⟨C,hc,lift⟩ := lift_correct ha (block_mem _ _ _ _) law
  refine ⟨C,hc,fun δ η hd he hp hu u ok wide => ?_⟩
  let v (j) := if untouched P N r S j then u j else C*η
  have nn (j) : 0 ≤ v j := by unfold v;split;exact ok.1 j;positivity
  have eq : own P N r S v = u := by
    have e : own P N r S v = own P N r S u := by
      ext j;by_cases a : untouched P N r S j <;> simp [own,v,a]
    rw [e,own_ok ok]
  have ker : evalR (block P N r S) v = 0 := by
    ext i
    by_cases hi : i ∈ chargedSet P N r S
    · rw [block_score v hi,eq]
      exact (hi.1.2 _ ok).antisymm (ok.2 i hi.1.1)
    exact off_score _ hi
  have w (j) (a : used (block P N r S) j) : C*η ≤ v j := by
    unfold v;split
    next h => exact wide j h a
    exact le_rfl
  obtain ⟨x,inx,ne,lower⟩ := lift _ _ hd he hp hu v nn ker w
  refine ⟨own P N r S x,fun j => ?_,fun j => ?_,fun i hi => ?_,fun t i hi => score_own _ hi⟩
  · unfold own;split;exact inx j;exact ⟨0,by simp⟩
  · rw [← eq]
    unfold own;split;exact ne j;simp [mul_nonneg hc.le hp.le]
  rw [← block_score _ hi];exact lower _

theorem score_near {ε : ℝ} (hp : 0 ≤ ε) (ne : ∀ j, |x j - y j| ≤ ε) (i : I) :
    |score P N r x i - score P N r y i| ≤ size (rowGap P N r) * ε := by
  simpa only [eval_flip,score] using eval_near (rowGap P N r) hp ne i

omit [Fintype I] in
theorem child_size {v : J → ℝ} {δ η E : ℝ} (hd : 0 < δ) (he : δ ≤ η)
    (hu : η ≤ 1) (hp : 0 ≤ E) (nn : ∀ j, 0 ≤ x j) (nv : ∀ j, 0 ≤ v j)
    (ne : ∀ j, |δ^n*x j - v j| ≤ E*η) (j : J) :
    |δ^(n+1)*x j| ≤ ((∑ j, v j)+E)*η := by
  have b : δ^n*x j ≤ (∑ j, v j) + E := by
    linarith [(le_abs_self _).trans (ne j),single_le_sum (fun j _ => nv j) (mem_univ j),
      mul_le_of_le_one_right hp hu]
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hd.le _) (nn _)),pow_succ,mul_right_comm]
  exact mul_le_mul b he hd.le (add_nonneg (sum_nonneg fun j _ => nv j) hp)


end Graviterra.Capped.Peel

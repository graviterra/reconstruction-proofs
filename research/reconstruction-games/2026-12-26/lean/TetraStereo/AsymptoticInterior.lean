module
public import TetraStereo.AsymptoticRounding
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


theorem ok_sum (a : ℝ) (ha : 0 ≤ a) (hx : OK P N r S x) (hy : OK P N r S y) :
    OK P N r S (x + a • y) :=
  ⟨fun j => add_nonneg (hx.1 j) (mul_nonneg ha (hy.1 j)), fun i hi =>
    by rw [score_add];exact add_nonneg (hx.2 i hi) (mul_nonneg ha (hy.2 i hi))⟩

theorem ok_plus (hx : OK P N r S x) (hy : OK P N r S y) : OK P N r S (x+y) := by
  simpa using ok_sum 1 zero_le_one hx hy

theorem drain_nonneg (hx : ∀ j, 0 ≤ x j) (i : I) :
    0 ≤ evalR (drain P N) x i := by
  rw [eval_flip]
  refine sum_nonneg fun j _ => mul_nonneg (hx j) ?_
  unfold drain;split_ifs <;> norm_num

variable [Fintype I]

theorem wide_kernel (P N : J → Set I) (r : ℝ) (S : Set I) (C : ℝ) (hc : 0 < C) :
    ∃ x, OK P N r S x ∧
      ∀ j, untouched P N r S j → used (block P N r S) j → C ≤ x j := by
  let A := block P N r S
  obtain ⟨u,hu,ker⟩ := core_kernel A
  let s := ∑ j, C / u j
  have sp : 0 ≤ s := sum_nonneg fun j _ => div_nonneg hc.le (hu j).le
  let v := mask A (s • u)
  have nn (j) : 0 ≤ v j := by
    unfold v mask;split;exact mul_nonneg sp (hu _).le;exact le_rfl
  have e (i) : 0 ≤ evalR A v i := by
    unfold v;rw [mask_eval,eval_scale,ker];simp
  obtain ⟨x,ok,le⟩ := repair (block_ok (P:=P) (N:=N) (r:=r) (S:=S) nn e)
  refine ⟨x,ok,fun j hj a => le_trans ?_ (le j)⟩
  rw [own,ite_eq_left hj]
  unfold v A
  rw [mask,ite_eq_left a,Pi.smul_apply,smul_eq_mul,← div_le_iff₀ (hu j)]
  exact single_le_sum (fun i _ => div_nonneg hc.le (hu i).le) (mem_univ j)

/-- A simultaneous interior perturbation for honest integer lifting. -/
theorem interior (P N : J → Set I) (hr : 0 < r) (S : Set I) (C : ℝ) (hc : 0 < C) :
    ∃ w, OK P N r S w ∧
      (∀ j, untouched P N r S j → used (block P N r S) j → C ≤ w j) ∧
      (∀ i ∈ S, i ∉ blocked P N r S → C ≤ score P N r w i) ∧
      ∀ i ∈ chargedSet P N r S, C ≤ evalR (drain P N) w i := by
  obtain ⟨x,ox,large⟩ := wide_kernel P N r S C hc
  obtain ⟨z,oz,freeZ⟩ := free P N r S
  obtain ⟨f,of',freeF⟩ := scale_rows z oz (S \ blocked P N r S) r C hc
    (fun i hi => freeZ i hi.1 hi.2)
  obtain ⟨v,ov,_,hv⟩ := witness P N hr S
  obtain ⟨g,og,gain⟩ := scale_rows v ov (S \ rest P N r S) 0 (r*C) (mul_pos hr hc)
    (fun i hi => hv i hi.1 hi.2)
  refine ⟨_,ok_plus (ok_plus ox of') og,fun j hj a => ?_,fun i hi h => ?_,fun i hi => ?_⟩
  · simp only [Pi.add_apply];linarith [of'.1 j,og.1 j,large j hj a]
  · rw [score_plus,score_plus];linarith [freeF i ⟨hi,h⟩,ox.2 i hi,og.2 i hi]
  rw [eval_plus]
  apply le_trans _ (le_add_of_nonneg_left (drain_nonneg (P:=P) (N:=N) (ok_plus ox of').1 i))
  have b := gain i ⟨hi.1.1,fun h => h.2 hi⟩
  rw [score_time (r:=r),sub_zero] at b
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith [hi.1.2 g og]


end Graviterra.Capped.Peel

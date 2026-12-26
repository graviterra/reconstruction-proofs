module
public import TetraStereo.AsymptoticWitness
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}


theorem score_mono (ht : t ≤ r) (nn : ∀ j, 0 ≤ x j) (i : I) :
    score P N r x i ≤ score P N t x i := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (nn j)
  unfold rowGap;split_ifs <;> linarith

theorem score_bound_below (ht : 0 ≤ t) (hr : t ≤ r) (nn : ∀ j, 0 ≤ x j) (i : I) :
    -r * (∑ j, x j) ≤ score P N t x i := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (nn j)
  unfold rowGap;split_ifs <;> linarith

theorem score_interpolate (x : J → ℝ) (i : I) :
    r * score P N t x i = (r-t)*score P N 0 x i + t*score P N r x i := by
  simp only [score,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold rowGap;split_ifs <;> ring

variable [Fintype I]

theorem scale_rows (x : J → ℝ) (hx : OK P N r S x)
    (A : Set I) (a b : ℝ) (hb : 0 < b) (h : ∀ i ∈ A, 0 < score P N a x i) :
    ∃ y, OK P N r S y ∧ ∀ i ∈ A, b ≤ score P N a y i := by
  let s := ∑ i, |b / score P N a x i|
  have hs : 0 ≤ s := sum_nonneg fun _ _ => abs_nonneg _
  have eq (d : ℝ) (i) : score P N d (s • x) i = s * score P N d x i := by
    simp [score,mul_sum,mul_assoc]
  refine ⟨s • x,⟨fun j => mul_nonneg hs (hx.1 j),fun i hi => ?_⟩,fun i hi => ?_⟩
  · rw [eq];exact mul_nonneg hs (hx.2 i hi)
  rw [eq, ←div_le_iff₀ (h i hi)]
  have e := single_le_sum (s:=univ) (f := fun j => |b / score P N a x j|)
    (fun _ _ => abs_nonneg _) (mem_univ i)
  rwa [abs_of_pos (div_pos hb (h i hi))] at e

theorem served (P N : J → Set I) (hr : 0 < r) (S : Set I) :
    ∃ w, OK P N r S w ∧ ∀ t, 0 ≤ t → t ≤ r →
      ∀ i ∈ S, i ∉ rest P N r S → r-t ≤ score P N t w i := by
  obtain ⟨x,hx,_,h⟩ := witness P N hr S
  obtain ⟨w,ok,big⟩ := scale_rows x hx (S \ rest P N r S) 0 r hr
    (fun i hi => h i hi.1 hi.2)
  refine ⟨w,ok,fun t ht le i hi off => ?_⟩
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [score_interpolate]
  rw [mul_comm r (r-t)]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (big i ⟨hi,off⟩)
    (sub_nonneg.mpr le)) (mul_nonneg ht (ok.2 i hi))

omit [Fintype I] in
theorem extension (hr : 0 < r) (ht : 0 ≤ t) (lt : t < r)
    {w : J → ℝ} (ok : OK P N r S w)
    (gain : ∀ i ∈ S, i ∉ rest P N r S → r-t ≤ score P N t w i)
    (win : Wins P N t (rest P N r S) x) :
    Wins P N t S (x + ((1+r*(∑ j,x j))/(r-t)) • w) := by
  let a := (1+r*(∑ j,x j))/(r-t)
  have pos := sub_pos.mpr lt
  have nn : 0 ≤ ∑ j,x j := sum_nonneg fun j _ => win.1 j
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨fun j => add_nonneg (win.1 j) (mul_nonneg ha (ok.1 j)),fun i hi => ?_⟩
  rw [score_add]
  by_cases h : i ∈ rest P N r S
  · exact le_add_of_le_of_nonneg (win.2 i h)
      (mul_nonneg ha ((ok.2 i hi).trans (score_mono lt.le ok.1 i)))
  have e := mul_le_mul_of_nonneg_left (gain i hi h) ha
  unfold a at e
  rw [div_mul_cancel₀ _ pos.ne'] at e
  linarith [score_bound_below (N:=N) (P:=P) ht lt.le win.1 i]

end Graviterra.Capped.Peel

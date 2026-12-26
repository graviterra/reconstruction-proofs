module
public import TetraStereo.AsymptoticContraction
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

theorem score_add (x y : J → ℝ) (a : ℝ) (i : I) :
    score P N r (x + a • y) i = score P N r x i + a * score P N r y i := by
  simp only [score,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    sum_add_distrib,mul_assoc,← mul_sum]

theorem gain_at_zero (hr : 0 < r) (hx : ∀ j, 0 ≤ x j) {i : I}
    (h : 0 < score P N r x i ∨
      (0 ≤ score P N r x i ∧ ∃ j, 0 < x j ∧ active P N i j)) :
    0 < score P N 0 x i := by
  have le (j : J) : x j * rowGap P N r i j ≤ x j * rowGap P N 0 i j := by
    apply mul_le_mul_of_nonneg_left _ (hx j)
    unfold rowGap
    split_ifs <;> linarith
  rcases h with e|⟨e,j,hj,act⟩
  · exact e.trans_le (sum_le_sum fun k _ => le k)
  by_cases h : i ∈ P j
  · refine sum_pos' (fun k _ => mul_nonneg (hx _) ?_) ⟨j,mem_univ _,by simp [rowGap,h,hj]⟩
    unfold rowGap;split_ifs <;> norm_num
  exact e.trans_lt (sum_lt_sum (fun k _ => le k) ⟨j,mem_univ _,by
    simp [rowGap,h,act.resolve_left h,mul_pos hj hr]⟩)

theorem vanish {i : I} (hi : i ∈ rest P N r S) (ok : OK P N r S x)
    (j : J) (h : active P N i j) : x j = 0 := by
  exact le_antisymm (le_of_not_gt fun p =>
    hi.2 ⟨hi.1,x,⟨ok.1,fun a ha => ok.2 a ha.1⟩,j,p,h⟩) (ok.1 _)

variable [Fintype I]

theorem repair (ok : OK P N r (blocked P N r S) x) :
    ∃ z, OK P N r S z ∧ ∀ j, x j ≤ z j := by
  obtain ⟨y,hy,hpos⟩ := free P N r S
  let c (a : I) := -(score P N r x a) / score P N r y a
  let t := ∑ a, |c a|
  have nn : 0 ≤ t := sum_nonneg fun _ _ => abs_nonneg _
  have more (j) : x j ≤ (x+t • y) j :=
    le_add_of_nonneg_right (mul_nonneg nn (hy.1 j))
  refine ⟨_,⟨fun j => (ok.1 _).trans (more j),?_⟩,more⟩
  intro i hi
  rw [score_add]
  by_cases h : i ∈ blocked P N r S
  · exact add_nonneg (ok.2 _ h) (mul_nonneg nn (hy.2 i hi))
  have le : c i ≤ t := (le_abs_self _).trans (single_le_sum
    (f := fun a => |c a|) (fun _ _ => abs_nonneg _) (mem_univ _))
  exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀ (hpos i hi h)).mp le)

theorem witness (P N : J → Set I) (hr : 0 < r) (S : Set I) :
    ∃ w, OK P N r S w ∧ (∀ i ∈ S, i ∉ blocked P N r S → 0 < score P N r w i) ∧
      ∀ i ∈ S, i ∉ rest P N r S → 0 < score P N 0 w i := by
  obtain ⟨y,hy,hpos⟩ := free P N r S
  have each (i : I) :
      ∃ x, OK P N r S x ∧ (i ∈ S → i ∉ rest P N r S → 0 < score P N 0 x i) := by
    by_cases h : i ∈ charged P N r (blocked P N r S)
    · obtain ⟨hb,z,hz,j,hj,ha⟩ := h
      obtain ⟨x,ok,more⟩ := repair hz
      exact ⟨x,ok,fun _ _ => gain_at_zero hr ok.1
        (Or.inr ⟨ok.2 i hb.1,j,hj.trans_le (more j),ha⟩)⟩
    exact ⟨y,hy,fun hi off => gain_at_zero hr hy.1 (Or.inl
      (hpos i hi (fun hb => off ⟨hb,h⟩)))⟩
  choose x ok win using each
  let z j := ∑ i, x i j
  have nn (t : ℝ) (ht : t = r ∨ t = 0) (i : I) (hi : i ∈ S) (k : I) :
      0 ≤ score P N t (x k) i := by
    rcases ht with ht|ht
    · rw [ht];exact (ok k).2 _ hi
    rw [ht]
    refine sum_nonneg fun j _ => mul_nonneg ((ok _).1 _) ?_
    unfold rowGap;split_ifs <;> norm_num
  have eq (t : ℝ) (i : I) : score P N t z i = ∑ k, score P N t (x k) i := by
    simp only [score,z,sum_mul]
    rw [sum_comm]
  have le (i : I) (hi : i ∈ S) : 0 ≤ score P N r z i := by
    rw [eq];exact sum_nonneg fun k _ => nn _ (Or.inl rfl) i hi k
  refine ⟨y+(1:ℝ) • z,⟨fun j => add_nonneg (hy.1 j) (mul_nonneg one_pos.le
    (sum_nonneg fun k _ => (ok k).1 j)),fun i hi => ?_⟩,fun i hi h => ?_,fun i hi h => ?_⟩
  · rw [score_add,one_mul];exact add_nonneg (hy.2 i hi) (le i hi)
  · rw [score_add,one_mul];exact add_pos_of_pos_of_nonneg (hpos i hi h) (le i hi)
  rw [score_add,one_mul,eq]
  refine add_pos_of_nonneg_of_pos ?_ (sum_pos' (fun k _ => nn _ (Or.inr rfl) i hi k)
    ⟨i,mem_univ _,win i hi h⟩)
  refine sum_nonneg fun j _ => mul_nonneg (hy.1 _) ?_
  unfold rowGap;split_ifs <;> norm_num

end Graviterra.Capped.Peel

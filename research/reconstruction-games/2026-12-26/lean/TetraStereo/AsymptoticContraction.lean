module
public import TetraStereo.AsymptoticDual
public import TetraStereo.ClosureRounds
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}


def rest (P N : J → Set I) (r : ℝ) (S : Set I) :=
  blocked P N r S \ charged P N r (blocked P N r S)

def hit (P N : J → Set I) (S : Set I) (j : J) : ℝ :=
  if ∃ i ∈ S, active P N i j then 1 else 0

def mass (P N : J → Set I) (S : Set I) (x : J → ℝ) :=
  ∑ j, x j * hit P N S j

def Wins (P N : J → Set I) (t : ℝ) (S : Set I) (x : J → ℝ) :=
  (∀ j, 0 ≤ x j) ∧ ∀ i ∈ S, 1 ≤ score P N t x i

theorem mass_le (hx : ∀ j, 0 ≤ x j) : mass P N S x ≤ ∑ j, x j := by
  refine sum_le_sum fun j _ => mul_le_of_le_one_right (hx j) ?_
  unfold hit;split <;> norm_num

theorem score_bound (ht : t ≤ r) (hx : ∀ j, 0 ≤ x j) {i : I} (hi : i ∈ S) :
    score P N t x i ≤ score P N r x i + (r-t)*mass P N S x := by
  unfold score mass
  rw [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h : ∃ i ∈ S, active P N i j
  · simp only [hit,h,↓reduceIte,mul_one,rowGap]
    split_ifs <;> nlinarith [mul_nonneg (sub_nonneg.mpr ht) (hx j)]
  have a : i ∉ P j := fun hp => h ⟨i,hi,Or.inl hp⟩
  have b : i ∉ N j := fun hp => h ⟨i,hi,Or.inr hp⟩
  simp [hit,h,rowGap,a,b]

theorem last_lower (ne : (blocked P N r S).Nonempty) (ht : t ≤ r) (win : Wins P N t S x) :
    1 ≤ (r-t)*mass P N S x := by
  by_contra! fail
  have pos (i) (hi : i ∈ S) : 0 < score P N r x i := by
    linarith [win.2 i hi,score_bound (P:=P) (N:=N) ht win.1 hi]
  obtain ⟨i,hi⟩ := ne
  exact (pos i hi.1).not_ge (hi.2 x ⟨win.1,fun j h => (pos j h).le⟩)

variable [Fintype I]

theorem contraction_certificate (P N : J → Set I) (r : ℝ) (S : Set I) :
    ∃ u : (blocked P N r S) → ℝ, (∀ i, 0 ≤ u i) ∧
      ∀ j, (∑ i : blocked P N r S, u i * rowGap P N r i.val j) ≤
        -hit P N (rest P N r S) j := by
  apply Eliminate.dual (fun j (i : blocked P N r S) => rowGap P N r i.val j)
    (hit P N (rest P N r S))
  intro x hx hw
  refine sum_nonpos fun j _ => ?_
  have ok : OK P N r (blocked P N r S) x := ⟨hx,fun i hi => hw ⟨i,hi⟩⟩
  unfold hit
  split
  · next h =>
      obtain ⟨i,hi,ha⟩ := h
      have hz : x j ≤ 0 := le_of_not_gt fun p => hi.2 ⟨hi.1,x,ok,j,p,ha⟩
      simpa using hz
  · simp

theorem contraction (P N : J → Set I) (r : ℝ) (S : Set I) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, t ≤ r → ∀ x, Wins P N t S x →
      mass P N (rest P N r S) x ≤ C*((r-t)*mass P N S x) := by
  obtain ⟨u,hu,h⟩ := contraction_certificate P N r S
  let B := blocked P N r S
  have h0 : 0 ≤ ∑ i, u i := sum_nonneg fun i _ => hu i
  refine ⟨(∑ i, u i)+1,by positivity,fun t ht x hw => ?_⟩
  let H := (r-t)*mass P N S x
  have hH : 0 ≤ H := mul_nonneg (sub_nonneg.mpr ht) (sum_nonneg fun j _ =>
    mul_nonneg (hw.1 _) (by unfold hit;split <;> norm_num))
  have bd : -(∑ i, u i)*H ≤ ∑ i : B, u i * score P N r x i.val := by
    rw [← sum_neg_distrib,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [neg_mul,← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (hu i)
    unfold H
    linarith [hw.2 i.val i.property.1,score_bound (P:=P) (N:=N) ht hw.1 i.property.1]
  have cost : (∑ i : B, u i * score P N r x i.val) ≤ -mass P N (rest P N r S) x := by
    simp only [mass,score,mul_sum]
    rw [sum_comm,←sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    simpa only [mul_sum,mul_left_comm (u _) (x j),mul_neg] using
      mul_le_mul_of_nonneg_left (h j) (hw.1 j)
  change _ ≤ _ * H
  linarith

end Graviterra.Capped.Peel

module
public import TetraStereo.DiscountSaddle
public import TetraStereo.DiscountRank
public import Mathlib.Order.Filter.FilterProduct
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology Polynomial
open scoped Classical IntermediateField
/-! Graviterra · Rational absorbing games with arbitrary stage rewards. -/
namespace Graviterra.Discount
open Graviterra.Absorption
variable {I J : Type} [Fintype I] [Fintype J]


variable {F E : Type} [Field F] [Field E] [Algebra F E]
def cut (x : I → E) (y : J → E) (A : I → J → F) (i : I) (j : J) :=
  if x i ≠ 0 ∧ y j ≠ 0 then A i j else 0

omit [Fintype I] in
theorem cut_apply (x : I → E) (y : J → E) (A : I → J → F) (i) :
    linF (cut x y A) y i = if x i ≠ 0 then linF A y i else 0 := by
  by_cases hi : x i = 0
  · simp [cut,linF,hi]
  rw [ite_eq_left hi]
  unfold linF
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : y j = 0 <;> simp [cut,hi,hj]

omit [Fintype I] in
theorem cut_slack (x : I → E) (y : J → E) (A D : I → J → F) (v : E)
    (h : ∀ i, x i ≠ 0 → ∑ j, (algebraMap F E (A i j) - v * algebraMap F E (D i j))*y j = 0) :
    ∀ i, linF (cut x y A) y i = v * linF (cut x y D) y i := by
  intro i
  rw [cut_apply,cut_apply]
  split
  · rename_i hi
    apply sub_eq_zero.mp
    simpa only [linF,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] using h i hi
  · simp

theorem bound [CharZero F] (v : E) (A : I → J → F) (q : Matrix I J ℚ) (d : F)
    (x : I → E) (y : J → E)
    (hr : ∀ i, x i ≠ 0 → ∑ j, (algebraMap F E (A i j) -
      v * algebraMap F E (den q d i j))*y j = 0)
    (hc : ∀ j, y j ≠ 0 → ∑ i, (algebraMap F E (A i j) -
      v * algebraMap F E (den q d i j))*x i = 0)
    (hne : ∑ i, x i * linF (den q d) y i ≠ 0) :
    IsAlgebraic F v ∧ (minpoly F v).natDegree ≤ Fintype.card I ∧
      (minpoly F v).natDegree ≤ Fintype.card J ∧
      (minpoly F v).natDegree ≤ 1 + q.rank ∧
      (minpoly F v).natDegree ≤ 1 + (Matrix.of fun i j => 1 - q i j).rank := by
  let D := den q d
  have flip (M : I → J → F) : (fun j i => cut x y M i j) = cut y x (fun j i => M i j) := by
    ext j i
    simp [cut,and_comm]
  have he : ∑ i, x i * linF (cut x y D) y i ≠ 0 := by
    convert hne using 1
    refine sum_congr rfl fun i _ => ?_
    rw [cut_apply]
    by_cases h : x i = 0 <;> simp [D,h]
  have L := pencil_degree v (cut x y A) (cut x y D) x y (cut_slack x y A D v hr)
    (by rw [flip,flip];exact cut_slack y x (fun j i => A i j) (fun j i => D i j) v hc) he
  let f := linF (cut x y D) y
  let := Module.Finite.span_of_finite F (Set.finite_range f)
  let := Module.Finite.span_of_finite F (Set.finite_range y)
  obtain ⟨alg,df⟩ := L (Submodule.span F (Set.range f)) (fun i => Submodule.subset_span (Set.mem_range_self i))
  have dy := (L (Submodule.span F (Set.range y)) (fun i => by
    refine Submodule.sum_mem _ fun j _ => ?_
    simpa only [Algebra.smul_def] using (Submodule.span F (Set.range y)).smul_mem
      (cut x y D i j) (Submodule.subset_span (Set.mem_range_self j)))).2
  have eq : f = (fun i => if x i ≠ 0 then linF D y i else 0) := funext (cut_apply x y D)
  refine ⟨alg,df.trans (span_count f),dy.trans (span_count y),df.trans ?_,df.trans ?_⟩
  · rw [eq]
    exact span_rank q d (1-d) (fun i => x i ≠ 0) y
  · let Z := Matrix.of fun i j => 1 - q i j
    have e : D = (fun i j => 1 + (d-1) * (Z i j:F)) := by
      ext i j
      simp [D,den,Z]
      ring
    rw [eq,e]
    exact span_rank Z (1:F) (d-1) (fun i => x i ≠ 0) y

end Graviterra.Discount


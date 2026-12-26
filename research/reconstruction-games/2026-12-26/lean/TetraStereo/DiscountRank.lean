module
public import TetraStereo.DiscountDegree
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Graviterra • a uniform degree budget from the rational absorption matrix. -/
@[expose] public noncomputable section
open Module Matrix Finset
namespace Graviterra.Discount
variable {I J : Type} [Fintype I] [Fintype J]
variable {F E : Type} [Field F] [Field E] [Algebra F E] [CharZero F]

/-- On any set of active rows, the constant reward contributes at most one dimension.
The absorption term contributes at most the rank of the original rational matrix,
even if the two coefficient fields have infinite degree. -/
theorem span_rank (Q : Matrix I J ℚ) (a b : F) (p : I → Prop) [DecidablePred p] (y : J → E) :
    finrank F (Submodule.span F (Set.range (fun i =>
      if p i then linF (fun i j => a + b * (Q i j : F)) y i else 0))) ≤ 1 + Q.rank := by
  let W := Submodule.span ℚ (Set.range Q.row)
  let m := finrank ℚ W
  let c := finBasis ℚ W
  let v : Option (Fin m) → E
    | none => ∑ j, algebraMap F E a * y j
    | some k => ∑ j, algebraMap F E (b * ((c k).val j : F)) * y j
  let U := Submodule.span F (Set.range v)
  have hv (k) : v k ∈ U := Submodule.subset_span (Set.mem_range_self _)
  have h : finrank F U ≤ 1 + Q.rank := by
    apply (span_count (F:=F) v).trans
    simp [m,W,Matrix.finrank_span_range_row,add_comm]
  let : Module.Finite F U := Module.Finite.span_of_finite F (Set.finite_range v)
  apply le_trans _ h
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  dsimp only
  split
  case isFalse => exact U.zero_mem
  case isTrue =>
    let r : W := ⟨Q.row i, Submodule.subset_span (Set.mem_range_self _)⟩
    let w := c.repr r
    have he (j : J) : ∑ k, w k * (c k).val j = Q i j := by
      have e := congrArg W.subtype (c.sum_repr r)
      have ee := congrFun e j
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ee
      exact ee
    have ht : linF (fun i j => a + b * (Q i j : F)) y i =
        v none + ∑ k, (w k : F) • v (some k) := by
      simp only [linF, v, map_add, add_mul, sum_add_distrib, Algebra.smul_def, mul_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← he j]
      simp only [Rat.cast_sum, Rat.cast_mul, mul_sum, map_sum, map_mul, sum_mul]
      exact sum_congr rfl fun k _ => by ring
    rw [ht]
    exact U.add_mem (hv none) (U.sum_mem fun k _ => U.smul_mem _ (hv (some k)))

end Graviterra.Discount


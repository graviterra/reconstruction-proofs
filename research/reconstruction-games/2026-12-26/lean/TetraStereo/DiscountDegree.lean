module
public import TetraStereo.GameNecessity
public import Mathlib.Order.Filter.FilterProduct
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology Polynomial
open scoped Classical IntermediateField
/-! Graviterra · Rational absorbing games with arbitrary stage rewards. -/
namespace Graviterra.Discount
open Graviterra.Absorption
variable {I J : Type} [Fintype I] [Fintype J]

variable {F E : Type} [Field F] [Field E] [Algebra F E]
def linF (A : I → J → F) (y : J → E) (i : I) : E :=
  ∑ j, algebraMap F E (A i j) * y j

omit [Fintype I] in
theorem map_linF (D : E →ₗ[F] E) (A : I → J → F) (y : J → E) (i : I) :
    D (linF A y i) = linF A (fun j => D (y j)) i := by
  unfold linF
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  simpa only [Algebra.smul_def] using map_smul D (A i j) (y j)

theorem swap_linF (x : I → E) (A : I → J → F) (y : J → E) :
    (∑ i, x i * linF A y i) = ∑ j, y j * linF (fun j i => A i j) x j := by
  simp only [linF, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- Degree obstruction, including singular pencils and signed vectors. -/
theorem pencil_degree (α : E) (A Q : I → J → F) (x : I → E) (y : J → E)
    (hr : ∀ i, linF A y i = α * linF Q y i)
    (hl : ∀ j, linF (fun j i => A i j) x j = α * linF (fun j i => Q i j) x j)
    (hne : (∑ i, x i * linF Q y i) ≠ 0)
    (U : Submodule F E) [FiniteDimensional F U] (hu : ∀ i, linF Q y i ∈ U) :
    IsAlgebraic F α ∧ (minpoly F α).natDegree ≤ finrank F U := by
  by_contra h
  obtain ⟨D,hD⟩ := finite_differentiation α U h
  let z := fun j => D (y j)
  have hs (i : I) : linF Q y i = linF A z i - α * linF Q z i := by
    dsimp [z]
    rw [← map_linF,← map_linF,hr,hD _ (hu i)]
    ring
  apply hne
  simp only [hs,mul_sub, sum_sub_distrib, mul_left_comm (x _) α, ← mul_sum]
  rw [swap_linF x A,swap_linF x Q]
  simp only [hl,mul_left_comm (z _) α,← mul_sum,sub_self]

theorem span_count {K : Type} [Fintype K] (f : K → E) :
    finrank F (Submodule.span F (Set.range f)) ≤ Fintype.card K := by
  apply (finrank_span_le_card (R := F) _).trans
  rw [Set.toFinset_card]
  exact Fintype.card_range_le f


end Graviterra.Discount

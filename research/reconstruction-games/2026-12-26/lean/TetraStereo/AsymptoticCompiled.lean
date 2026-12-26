module
public import TetraStereo.AsymptoticTable
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open Module
open scoped IntermediateField
variable {J L : Type} [Fintype J] [DecidableEq I] [DecidableEq J]
variable {K : IntermediateField ℚ ℝ}

variable {r : ℝ}

/-- The computed table describes precisely the Euclidean closure of
the integer image. All columns are retained, even at zero rank. -/
theorem compile_iff (ha : IsAlgebraic ℚ r) (A : Matrix I J ℚ⟮r⟯)
    (rows : List I) (hr : ∀ i, i ∈ rows) (cols : List J) (hc : ∀ j, j ∈ cols)
    (coords : List L) (ht : ∀ t, t ∈ coords) (basis : Basis L ℚ ℚ⟮r⟯) (b : I → ℝ) :
    b ∈ closure (lattice fun i j => (A i j:ℝ)) ↔
    let out := compile A rows cols coords (fun x t => basis.repr x t)
    let v := evalR (fun k i => (out.1 k i:ℝ)) b
    evalR (fun i k => (A i k:ℝ)) v = b ∧
      ∀ u : J ⊕ J, ∃ n : ℤ, (∑ k, out.2 u k * v k) = n := by
  let S := sweep A rows cols
  let Q := S * A
  let P k i := (S k i:ℝ)
  let U i j := (A i j:ℝ)
  let V k j := (Q k j:ℝ)
  have hA (i j) : U i j = ∑ k, U i k * V k j := by
    have e : (A * Q) i j = A i j := by rw [show A * Q = A from inner A rows hr cols hc]
    rw [Matrix.mul_apply] at e
    simpa [U,V] using! congrArg ℚ⟮r⟯.subtype e.symm
  have hP (k j) : V k j = ∑ i, P k i * U i j := by
    simp [V,Q,Matrix.mul_apply,P,U]
  have eq := resonance_iff basis (fun i j => Q i j) _
    (directions_full hc) _ (eqRows_full hc ht) (evalR P b)
  dsimp only [compile]
  rw [← eq]
  constructor
  · exact closure_coordinates U U V P hA hP b
  rintro ⟨hfix,res⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let d := min (ε/2) 1
  have hd : 0 < d := lt_min (half_pos he) zero_lt_one
  let B := ∑ k, |evalR P b k|
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb' (k) : |evalR P b k| ≤ B := single_le_sum (f := fun k => |evalR P b k|)
    (fun _ _ => abs_nonneg _) (mem_univ k)
  obtain ⟨_,_,ha⟩ := approx r ha (fun i j => Q i j) B _ hb (size_one U)
  obtain ⟨z,n,_,_,hv⟩ := ha _ res hb' d hd (min_le_right _ _)
  refine ⟨_,⟨combine id z n,rfl⟩,(dist_pi_lt_iff he).mpr fun i => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ ((min_le_left (ε/2) 1).trans_lt (half_lt_self he))
  have hR := zero_lt_one.trans_le (size_one U)
  let a k := (n k:ℝ) + evalR V (fun j => (z j:ℝ)) k
  change |b i - evalR U (fun j => (combine id z n j:ℝ)) i| ≤ d
  rw [assemble id U U V (fun _ _ => rfl) hA]
  have e : b i - evalR U a i = evalR U (fun k => evalR P b k - a k) i := by
    rw [← congrFun hfix i]
    simp only [P,S,U,evalR,mul_sub,sum_sub_distrib]
  change |b i - evalR U a i| ≤ d
  rw [e]
  have t := growth U (fun k => evalR P b k - a k) zero_le_one
    (div_pos hd hR).le (fun k => by rw [mul_one];exact hv k) i
  rwa [mul_one,mul_div_cancel₀ _ hR.ne'] at t




end Graviterra.Transfer.IntegralKernel

module
public import TetraStereo.LimitUniform
public import TetraStereo.GameField
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! Graviterra · A finite-dimensional transference bound by projection. -/
@[expose] public noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace Graviterra.Transfer
open Matrix
open Graviterra.Absorption
open scoped Classical IntermediateField
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

def tests (b : I → ℝ) : Submodule ℤ (I → ℤ) where
  carrier := {u | ∃ n : ℤ, (∑ i, (u i:ℝ)*b i) = n}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro u w ⟨x,h⟩ ⟨y,g⟩
    exact ⟨x+y,by simp [add_mul,sum_add_distrib,h,g]⟩
  smul_mem' := by
    rintro k u ⟨x,h⟩
    exact ⟨k*x,by simp [mul_assoc,← mul_sum,h]⟩

omit [Fintype J] in
theorem finite_constraints (Q : I → J → ℝ) :
    ∃ s : Finset (I → ℤ), ∀ b, resonance Q b ↔ ∀ u ∈ s, ∃ n : ℤ, (∑ i, u i * b i) = n := by
  let S := ⨅ j, tests (fun i => Q i j)
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian S
  refine ⟨s,fun b => ?_⟩
  have equiv : resonance Q b ↔ S ≤ tests b := by
    constructor
    · intro h u hu
      have hu' : ∀ j, ∃ n : ℤ, (∑ i, u i * Q i j) = n :=
        (Submodule.mem_iInf (fun j => tests (fun i => Q i j))).mp hu
      choose v hv using hu'
      exact h u v fun j => sub_eq_zero.mpr (hv j)
    · intro h u v hv
      exact h (show u ∈ S from (Submodule.mem_iInf (fun j => tests (fun i => Q i j))).mpr fun j => ⟨v j,sub_eq_zero.mp (hv j)⟩)
  rw [equiv,← hs,Submodule.span_le]
  exact Iff.rfl

/-- A finite family of field-linear identities and integral tests describes the whole closure. -/
theorem finite_description (r : ℝ) (h : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯) :
    ∃ (T : Type) (_ : Fintype T) (f : T → J) (P : T → I → ℚ⟮r⟯) (s : Finset (T → ℤ)),
    ∀ b, b ∈ closure (lattice fun i j => (A i j:ℝ)) ↔
      let v := evalR (fun k i => (P k i:ℝ)) b
      evalR (fun i k => (A i (f k):ℝ)) v = b ∧
        ∀ u ∈ s, ∃ n : ℤ, (∑ k, u k * v k) = n := by
  obtain ⟨T,inst,R,Q,P₀,f,hf,hA,hP⟩ := coordinates A
  let P k i := (P₀ k i:ℝ)
  let U i j := (A i j:ℝ)
  let V k j := (Q k j:ℝ)
  obtain ⟨s,hs⟩ := finite_constraints V
  refine ⟨T,inst,f,P₀,s,fun b => ?_⟩
  have hr : R = (fun i k => (A i (f k):ℝ)) := funext fun i => funext (hf i)
  dsimp only
  rw [← hr,← hs]
  constructor
  · exact closure_coordinates U R V P hA hP b
  rintro ⟨hfix,res⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let d := min (ε/2) 1
  have hd : 0 < d := lt_min (half_pos he) zero_lt_one
  let B := ∑ k, |evalR P b k|
  have hb : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb' (k) : |evalR P b k| ≤ B := single_le_sum (f := fun k => |evalR P b k|)
    (fun _ _ => abs_nonneg _) (mem_univ k)
  obtain ⟨_,_,ha⟩ := approx r h Q B _ hb (size_one R)
  obtain ⟨z,n,_,_,hv⟩ := ha _ res hb' d hd (min_le_right _ _)
  refine ⟨_,⟨combine f z n,rfl⟩,(dist_pi_lt_iff he).mpr fun i => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ ((min_le_left (ε/2) 1).trans_lt (half_lt_self he))
  have hR := zero_lt_one.trans_le (size_one R)
  let a k := (n k:ℝ) + evalR V (fun j => (z j:ℝ)) k
  change |b i - evalR U (fun j => (combine f z n j:ℝ)) i| ≤ d
  rw [assemble f U R V hf hA]
  have e : b i - evalR R a i = evalR R (fun k => evalR P b k - a k) i := by
    rw [← congrFun hfix i]
    simp only [P,evalR,mul_sub,sum_sub_distrib]
  change |b i - evalR R a i| ≤ d
  rw [e]
  have t := growth R (fun k => evalR P b k - a k) zero_le_one
    (div_pos hd hR).le (fun k => by rw [mul_one];exact hv k) i
  rwa [mul_one,mul_div_cancel₀ _ hR.ne'] at t

end Graviterra.Transfer


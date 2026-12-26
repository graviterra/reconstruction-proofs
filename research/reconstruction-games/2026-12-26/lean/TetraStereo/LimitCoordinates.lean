module
public import TetraStereo.LimitImages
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

variable {K : IntermediateField ℚ ℝ}

theorem coordinates (A : I → J → K) :
    ∃ (T : Type) (_ : Fintype T) (R : I → T → ℝ) (Q : T → J → K) (P : T → I → K) (f : T → J),
      (∀ i k, R i k = A i (f k)) ∧
      (∀ i j, (A i j:ℝ) = ∑ k, R i k * (Q k j:ℝ)) ∧
      ∀ k j, (Q k j:ℝ) = ∑ i, (P k i:ℝ) * (A i j:ℝ) := by
  let col := fun j i => A i j
  obtain ⟨s,hsub,hspan,hi⟩ := exists_linearIndependent K (Set.range col)
  let := ((Set.finite_range col).subset hsub).fintype
  let M : Matrix I s K := Matrix.of (fun i j => j.val i)
  have hinj : Function.Injective M.mulVecLin :=
    Matrix.mulVec_injective_iff.mpr (show LinearIndependent K M.col from hi)
  obtain ⟨L,hL⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have agree (z) (hz : z ∈ Submodule.span K s) : M.mulVecLin (L z) = z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      have e : M.mulVecLin (Pi.single (⟨z,hz⟩ : s) 1) = z := by
        ext i; simp [M,mulVec,dotProduct,Pi.single_apply]
      rw [← e]
      exact congrArg M.mulVecLin (DFunLike.congr_fun hL _)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul t x _ hx => rw [map_smul,map_smul,hx]
  choose f hf using fun k : s => hsub k.property
  refine ⟨s,inferInstance,fun i k => (k.val i:ℝ),fun k j => L (col j) k,
    fun k i => (LinearMap.toMatrix' L k i : K),f,?_,?_,?_⟩
  · intro i k
    exact congrArg (fun z => (z i:ℝ)) (hf k).symm
  · intro i j
    have h : col j ∈ Submodule.span K s := by
      rw [hspan];exact Submodule.subset_span (Set.mem_range_self j)
    have e := congrFun (agree _ h) i
    change ∑ k : s, k.val i * L (col j) k = A i j at e
    simpa using! congrArg K.subtype e.symm
  · intro k j
    have e := congrFun (LinearMap.toMatrix'_mulVec L (col j)) k
    change ∑ i, LinearMap.toMatrix' L k i * A i j = L (col j) k at e
    simpa using! congrArg K.subtype e.symm

def evalR (A : I → J → ℝ) (z : J → ℝ) (i : I) := ∑ j, A i j * z j
def lattice (A : I → J → ℝ) : Set (I → ℝ) := Set.range fun z : J → ℤ => evalR A (fun j => (z j:ℝ))

omit [Fintype I] in
theorem compR (R : I → L → ℝ) (Q : L → J → ℝ) (A : I → J → ℝ)
    (h : ∀ i j, A i j = ∑ l,R i l * Q l j) (x : J → ℝ) :
    evalR R (evalR Q x) = evalR A x := by
  ext i
  simp only [evalR,h,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

omit [Fintype I] in
theorem contR (R : I → J → ℝ) : Continuous (evalR R) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_apply j)

theorem resonant (Q : I → J → ℝ) (b : I → ℝ) (hb : b ∈ closure (lattice Q)) :
    resonance Q b := by
  intro u v hv
  let T (x : I → ℝ) := ∑ i, u i * x i
  have ht : Continuous T := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)
  suffices h : b ∈ T ⁻¹' Set.range ((↑) : ℤ → ℝ) by
    obtain ⟨n,hn⟩ := h
    exact ⟨n,hn.symm⟩
  refine closure_minimal ?_ (Int.isClosedEmbedding_coe_real.isClosed_range.preimage ht) hb
  rintro _ ⟨z,rfl⟩
  refine ⟨∑ j,v j * z j,?_⟩
  simp only [T,evalR,Int.cast_sum,Int.cast_mul,mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_congr rfl fun j _ => by rw [← sum_mul,sub_eq_zero.mp (hv j)]

end Graviterra.Transfer


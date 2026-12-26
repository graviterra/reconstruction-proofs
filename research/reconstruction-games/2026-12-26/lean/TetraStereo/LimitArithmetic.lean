module
public import TetraStereo.LimitDeterminant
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

theorem uniform_bound (M : L → I → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (n : L → ℤ), (∀ l, |(n l:ℝ)| ≤ t) →
      ∀ i, |∑ l, (n l:ℝ)*M l i| ≤ C*t := by
  let B l := ∑ i, |M l i|
  have h l : 0 ≤ B l := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+∑ l,B l,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => h i),
    fun t ht n hn i => ?_⟩
  apply (abs_sum_le_sum_abs _ _).trans
  rw [add_mul,one_mul,sum_mul]
  apply le_add_of_nonneg_of_le ht.le
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul (single_le_sum (fun j _ => abs_nonneg (M l j)) (mem_univ i))
    (hn l) (abs_nonneg _) (h l)

theorem arithmetic [Nonempty I] {K : IntermediateField ℚ ℝ} (b : Basis I ℚ K) (a : L → K) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → ∀ n : L → ℤ, (∀ l, |(n l:ℝ)| ≤ t) →
    let z := ∑ l, (n l:ℝ) * (a l:ℝ)
    z ≠ 0 → c ≤ t^(Fintype.card I-1)*|z| := by
  let Φ : K →+* Matrix I I ℝ := liftQ.comp (Algebra.leftMulMatrix b).toRingHom
  let M (l : L) (ij : I × I) := Algebra.leftMulMatrix b (a l) ij.2 ij.1
  obtain ⟨d,hd,hint⟩ := clear (fun p : L × (I × I) => M p.1 p.2)
  obtain ⟨C,hC,hbound⟩ := uniform_bound (fun l ij => (d:ℝ)*(M l ij:ℝ))
  let c := ((Fintype.card (Equiv.Perm I):ℝ) * C^(Fintype.card I-1) * d)⁻¹
  refine ⟨c,by dsimp [c];positivity,?_⟩
  intro t ht n hn z hz
  let w : K := ∑ l, (n l) • a l
  have ew : (w:ℝ) = z := by simp [w,z,zsmul_eq_mul]
  have hw : w ≠ 0 := by intro e;apply hz;rw [← ew,e];rfl
  let A := (d:ℝ) • (Φ w)ᵀ
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det,det_smul,det_transpose]
    exact IsUnit.mul ((isUnit_iff_ne_zero.mpr (by positivity : (d:ℝ) ≠ 0)).pow _)
      ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_iff_ne_zero.mpr hw).map Φ))
  have ent (i j) : A i j = ∑ l, (n l:ℝ) * ((d:ℝ) * M l (i,j)) := by
    simp only [A,w,map_sum,map_zsmul]
    simp only [Matrix.smul_apply,transpose_apply,Matrix.sum_apply]
    simp only [zsmul_eq_mul,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    change (d:ℝ) * ((n l:ℝ)*(M l (i,j):ℝ)) = _
    ring
  have hi : 1 ≤ |A.det| := by
    refine integral_det A hA (fun i j => ?_)
    choose m hm using fun l => hint (l,i,j)
    refine ⟨∑ l,n l*m l,?_⟩
    rw [ent,Int.cast_sum]
    exact sum_congr rfl fun l _ => by rw [Int.cast_mul];exact congrArg ((n l:ℝ) * ·) (hm l)
  let v (i : I) : ℝ := b i
  have hv (i) : v i ≠ 0 := K.subtype.injective.ne (b.ne_zero i)
  have ev : (Φ w)ᵀ *ᵥ v = z • v := by
    ext i
    have e := congrArg K.subtype (b.sum_repr (w*b i))
    simp only [map_sum,map_mul,Algebra.smul_def] at e
    rw [Pi.smul_apply,smul_eq_mul,← ew]
    simp only [Matrix.mulVec,dotProduct,transpose_apply,Φ,RingHom.comp_apply,
      liftQ_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Algebra.leftMulMatrix_eq_repr_mul]
    exact e
  have he := det_eigen A v hv (d*z) (C*t) (by positivity)
    (fun i j => by rw [ent];exact hbound t ht n hn (i,j))
    (by unfold A;rw [smul_mulVec,ev,smul_smul])
  rw [mul_pow,abs_mul,abs_of_pos (by positivity : (0:ℝ) < d)] at he
  apply (inv_le_iff_one_le_mul₀' (by positivity)).mpr
  apply (hi.trans he).trans
  exact le_of_eq (by ring)

end Graviterra.Transfer


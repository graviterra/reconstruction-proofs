module
public import TetraStereo.LimitKronecker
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

theorem column_bound (A : Matrix I I ℝ) (v : I → ℝ) (k : I) {h : ℝ}
    (hh : 0 ≤ h) (ha : ∀ i j, |A i j| ≤ h) (hv : ∀ i, |v i| ≤ |v k|) :
    |(A.updateCol k v).det| ≤
      Fintype.card (Equiv.Perm I) * (h^(Fintype.card I-1)*|v k|) := by
  rw [det_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul,abs_mul,← Int.cast_abs, Equiv.Perm.sign_abs,
    Int.cast_one,one_mul,Finset.abs_prod,← prod_erase_mul _ _ (mem_univ k),updateCol_self]
  apply mul_le_mul _ (hv _) (abs_nonneg _) (by positivity)
  have e := prod_le_prod₀ (s := univ.erase k) (f := fun j => |A.updateCol k v (σ j) j|)
    (g := fun _ => h) (fun _ _ => abs_nonneg _) (fun j hj =>
      by rw [updateCol_ne (mem_erase.mp hj).1]; exact ha _ _)
  simpa [card_erase_of_mem] using e

theorem det_eigen [Nonempty I] (A : Matrix I I ℝ) (v : I → ℝ) (hv : ∀ i, v i ≠ 0)
    (z h : ℝ) (hh : 0 ≤ h) (ha : ∀ i j, |A i j| ≤ h)
    (he : A *ᵥ v = z • v) :
    |A.det| ≤ Fintype.card (Equiv.Perm I) * h^(Fintype.card I-1) * |z| := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => |v i|) univ_nonempty
  have e : (A.updateCol k (A *ᵥ v)).det = v k * A.det := by
    have ht := det_updateCol_sum A k v
    simp only [smul_eq_mul,mul_comm (v _) (A _ _)] at ht
    exact ht
  rw [he,det_updateCol_smul] at e
  apply le_of_mul_le_mul_left _ (abs_pos.mpr (hv k))
  rw [← abs_mul,← e,abs_mul]
  apply (mul_le_mul_of_nonneg_left (column_bound A v k hh ha (fun i => hk i (mem_univ i)))
    (abs_nonneg z)).trans
  exact le_of_eq (by ring)

theorem clear (B : L → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ m : ℤ, (d:ℝ) * B i = (m:ℝ) := by
  let d := ∏ i,(B i).den
  refine ⟨d,prod_pos (fun _ _ => Rat.den_pos _),fun i => ?_⟩
  have hd : (B i).den ∣ d := dvd_prod_of_mem _ (mem_univ i)
  obtain ⟨n,hn⟩ := hd
  refine ⟨(B i).num*n,?_⟩
  rw [hn,Nat.cast_mul, Rat.cast_def, Int.cast_mul,Int.cast_natCast]
  have hp : ((B i).den:ℝ) ≠ 0 := by exact_mod_cast (B i).den_ne_zero
  field_simp

theorem integral_det (A : Matrix I I ℝ) (ha : IsUnit A)
    (hi : ∀ i j, ∃ m : ℤ, A i j = (m:ℝ)) : 1 ≤ |A.det| := by
  choose B hB using hi
  let T := Matrix.of B
  have h : A = (Int.castRingHom ℝ).mapMatrix T := by ext i j;exact hB i j
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp ha
  rw [h,← RingHom.map_det] at hn ⊢
  have hne : T.det ≠ 0 := fun e => hn.ne_zero (by rw [e,map_zero])
  change 1 ≤ |(T.det:ℝ)|
  exact_mod_cast Int.one_le_abs hne
end Graviterra.Transfer


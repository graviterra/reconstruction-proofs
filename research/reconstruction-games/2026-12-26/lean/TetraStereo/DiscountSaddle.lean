module
public import TetraStereo.DiscountOrders
public import Mathlib.Order.Filter.FilterProduct
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology Polynomial
open scoped Classical IntermediateField
/-! Graviterra · Rational absorbing games with arbitrary stage rewards. -/
namespace Graviterra.Discount
open Graviterra.Absorption
variable {I J : Type} [Fintype I] [Fintype J]


theorem slack (M : I → J → ℝ) (x : Mix I) (y : Mix J)
    (hc : ∀ j, 0 ≤ ∑ i, M i j * x.p i)
    (hr : ∀ i, (∑ j, M i j * y.p j) ≤ 0) :
    (∀ i, x.p i * (∑ j, M i j * y.p j) = 0) ∧
    (∀ j, y.p j * (∑ i, M i j * x.p i) = 0) := by
  have u i (_ : i ∈ univ) := mul_nonpos_of_nonneg_of_nonpos (x.nonneg i) (hr i)
  have w j (_ : j ∈ univ) := mul_nonneg (y.nonneg j) (hc j)
  have e : ∑ i, x.p i * (∑ j, M i j * y.p j) = ∑ j, y.p j * (∑ i, M i j * x.p i) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  have hz := le_antisymm (sum_nonpos u) (e.symm ▸ sum_nonneg w)
  exact ⟨fun i => (sum_eq_zero_iff_of_nonpos u).mp hz i (mem_univ _),
    fun j => (sum_eq_zero_iff_of_nonneg w).mp (e.symm.trans hz) j (mem_univ _)⟩

def num {F : Type} [Field F] (g q w : I → J → ℚ) (d : F) (i : I) (j : J) :=
  d * g i j + (1-d) * (q i j * (w i j : F))
def den {F : Type} [Field F] (q : I → J → ℚ) (d : F) (i : I) (j : J) :=
  d + (1-d) * q i j
def valueMatrix {F : Type} [Field F] (g q w : I → J → ℚ) (d v : F) (i : I) (j : J) :=
  num g q w d i j - v * den q d i j

def liftSeq (x : ℕ → Mix I) (i : I) : H := emb fun n => (x n).p i

theorem emb_sum (f : ℕ → I → ℝ) :
    emb (fun n => ∑ i, f n i) = ∑ i, emb (fun n => f n i) := by
  rw [← map_sum]
  congr 1
  ext n
  simp

theorem emb_rat (r : ℚ) : emb (fun _ => (r : ℝ)) = r := map_ratCast
  (emb.comp (Pi.constRingHom ℕ ℝ)) _

theorem lift_slack (M : ℕ → I → J → ℝ) (x : ℕ → Mix I) (y : ℕ → Mix J)
    (h : ∀ n i, (x n).p i * (∑ j, M n i j * (y n).p j) = 0)
    (i : I) (hi : liftSeq x i ≠ 0) :
    ∑ j, emb (fun n => M n i j) * liftSeq y j = 0 := by
  have he : (fun n => (x n).p i * (∑ j, M n i j * (y n).p j)) = 0 := funext (fun n => h n i)
  apply (mul_eq_zero.mp (show liftSeq x i * (∑ j, emb (fun n => M n i j) * liftSeq y j) = 0 from ?_)).resolve_left hi
  rw [← map_zero emb,← he]
  change _ = liftSeq x i * emb (fun n => ∑ j, M n i j * (y n).p j)
  rw [emb_sum (fun n j => M n i j * (y n).p j)]
  rfl


omit [Fintype I] [Fintype J] in
theorem emb_value (g q w : I → J → ℚ) (d v : ℕ → ℝ) (i j) :
    emb (fun n => valueMatrix g q w (d n) (v n) i j) =
    valueMatrix g q w (emb d) (emb v) i j := by
  unfold valueMatrix num den
  rw [← emb_rat (g i j),← emb_rat (q i j),← emb_rat (w i j)]
  rfl

omit [Fintype I] [Fintype J] in
theorem emb_den (q : I → J → ℚ) (d : ℕ → ℝ) (i j) :
    emb (fun n => den q (d n) i j) = den q (emb d) i j := by
  unfold den
  rw [← emb_rat (q i j)]
  rfl

theorem den_pos (q : I → J → ℚ) (d : ℕ → ℝ) (x : ℕ → Mix I) (y : ℕ → Mix J)
    (hq : ∀ i j, 0 ≤ q i j) (hd : ∀ n, 0 < d n ∧ d n ≤ 1) :
    ∑ i, liftSeq x i * ∑ j, den q (emb d) i j * liftSeq y j ≠ 0 := by
  let r n i := ∑ j, den q (d n) i j * (y n).p j
  let f n := ∑ i, (x n).p i * r n i
  have e : emb f = ∑ i, liftSeq x i * ∑ j, den q (emb d) i j * liftSeq y j := by
    rw [emb_sum (fun n i => (x n).p i * r n i)]
    refine sum_congr rfl fun i _ => ?_
    change liftSeq x i * emb (fun n => r n i) = _
    rw [emb_sum (fun n j => den q (d n) i j * (y n).p j)]
    simp only [← emb_den]
    rfl
  rw [← e]
  apply ne_of_gt
  apply Germ.coe_pos.mpr
  refine Eventually.of_forall fun n => (hd n).1.trans_le ?_
  have lb (i) : d n ≤ r n i := by
    calc
      d n = ∑ j, d n * (y n).p j := by rw [← mul_sum,(y n).prob,mul_one]
      _ ≤ r n i := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hd n).2)
          (by exact_mod_cast hq i j))) ((y n).nonneg j)
  calc
    d n = ∑ i, (x n).p i * d n := by rw [← sum_mul,(x n).prob,one_mul]
    _ ≤ f n := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lb i) ((x n).nonneg i)

end Graviterra.Discount


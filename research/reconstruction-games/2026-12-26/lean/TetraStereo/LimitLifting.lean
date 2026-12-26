module
public import TetraStereo.LimitCoordinates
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

def size (A : I → J → ℝ) : ℝ := 1+∑ i,∑ j,|A i j|
theorem size_one (A : I → J → ℝ) : 1 ≤ size A :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem growth (A : I → J → ℝ) (x : J → ℝ) {t B : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ B)
    (hx : ∀ j, |x j| *t ≤ B) (i) : |evalR A x i| *t ≤ size A * B := by
  have h : ∑ j, |A i j| ≤ size A :=
    (single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  apply le_trans _ (mul_le_mul_of_nonneg_right h hp)
  unfold evalR
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) ht).trans
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

theorem approx (r : ℝ) (h : IsAlgebraic ℚ r) (Q : I → J → ℚ⟮r⟯)
    (B H : ℝ) (hp : 0 ≤ B) (hH : 1 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ b, resonance (fun i j => (Q i j:ℝ)) b →
      (∀ i, |b i| ≤ B) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (z : J → ℤ) (n : I → ℤ),
        (∀ j, |(z j:ℝ)| * ε^((minpoly ℚ r).natDegree-1) ≤ C) ∧
        (∀ i, |(n i:ℝ)| * ε^((minpoly ℚ r).natDegree-1) ≤ C) ∧
        (∀ i, |b i - (n i + ∑ j, (Q i j:ℝ) * z j)| ≤ ε/H) := by
  let R (i) (j) := (Q i j:ℝ)
  obtain ⟨C,hc,ha⟩ := integer_images r h Q
  let k := (minpoly ℚ r).natDegree-1
  let X := C * H^k
  have hX : 0 < X := by unfold X;positivity
  have hR := zero_lt_one.trans_le (size_one R)
  refine ⟨X + (B+1+size R*X),by positivity,fun b hb hb' ε he he' => ?_⟩
  have hp' := zero_lt_one.trans_le hH
  have he'' := (div_le_one hp').mpr (he'.trans hH)
  obtain ⟨z,n,hz,hn⟩ := ha b hb _ (div_pos he hp') he''
  have hz' (j) : |(z j:ℝ)| * ε^k ≤ X := by
    have e := hz j
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hp' _)] at e
    exact e
  refine ⟨z,n,fun j => (hz' j).trans (le_add_of_nonneg_right (by positivity)),fun i => ?_,hn⟩
  have hu := growth R (fun j => (z j:ℝ)) (pow_nonneg he.le k) hX.le hz' i
  have hsub : |b i - (n i + evalR R (fun j => (z j:ℝ)) i)| ≤ 1 := (hn i).trans he''
  have en : |(n i:ℝ)| ≤ B + 1 + |evalR R (fun j => (z j:ℝ)) i| := by
    rw [abs_le] at hsub ⊢
    have h := abs_le.mp (hb' i)
    constructor <;> linarith [le_abs_self (evalR R (fun j => (z j:ℝ)) i),
      neg_le_abs (evalR R (fun j => (z j:ℝ)) i)]
  apply (mul_le_mul_of_nonneg_right en (pow_nonneg he.le k)).trans
  rw [add_mul]
  linarith [mul_le_of_le_one_right (show 0 ≤ B+1 by positivity) (pow_le_one₀ he.le he' (n:=k))]

variable (f : L → J)
def select (f : L → J) (j : J) (k : L) : ℝ := if j = f k then 1 else 0
def combine (f : L → J) (z : J → ℤ) (n : L → ℤ) (j : J) :=
  z j + ∑ k, if j = f k then n k else 0

omit [Fintype J] in
theorem combine_real (z : J → ℤ) (n : L → ℤ) (j : J) :
    (combine f z n j:ℝ) = z j + evalR (select f) (fun k => (n k:ℝ)) j := by
  simp [combine,select,evalR,ite_mul,apply_ite Int.cast]

omit [Fintype I] in
theorem assemble (A : I → J → ℝ) (R : I → L → ℝ) (Q : L → J → ℝ)
    (hf : ∀ i k, R i k = A i (f k))
    (h : ∀ i j, A i j = ∑ k, R i k * Q k j) (z : J → ℤ) (n : L → ℤ) :
    evalR A (fun j => (combine f z n j:ℝ)) =
    evalR R (fun k => (n k:ℝ) + evalR Q (fun j => (z j:ℝ)) k) := by
  have eq := compR R Q A h (fun j => (z j:ℝ))
  have eq' := compR A (select f) R (fun i k => by simp [select, mul_ite,hf]) (fun k => (n k:ℝ))
  ext i
  simp only [combine_real,evalR,mul_add,sum_add_distrib]
  exact (congrArg₂ (· + ·) (congrFun eq i).symm (congrFun eq' i)).trans (add_comm _ _)

end Graviterra.Transfer


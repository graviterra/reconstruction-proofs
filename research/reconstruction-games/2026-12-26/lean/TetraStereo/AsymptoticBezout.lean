module
public import TetraStereo.LimitRelations
public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.BigOperators.Pi
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]


/-- The rows and columns use integer vectors. All functions here accept
finite data and compute with exact signed integer arithmetic. -/
def read (a x : I → ℤ) := ∑ i, a i * x i

theorem read_add (a x y : I → ℤ) : read a (x+y) = read a x + read a y := by
  simp [read,mul_add,sum_add_distrib]

theorem read_sub (a x y : I → ℤ) : read a (x-y) = read a x - read a y := by
  simp [read,mul_sub,sum_sub_distrib]

theorem read_scale (a x : I → ℤ) (n : ℤ) : read a (n • x) = n * read a x := by
  simp [read,mul_sum,mul_left_comm n]

theorem read_sum (a t : I → ℤ) (B : I → I → ℤ) :
    read a (∑ j, t j • B j) = ∑ j, t j * read a (B j) := by
  simp only [read,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm];simp only [mul_left_comm]

/-- Accumulate a Bézout vector for the values of a row on the listed
columns, keeping the vector itself in the old lattice. -/
def pivot (a : I → ℤ) (B : I → I → ℤ) : List I → I → ℤ
  | [] => 0
  | j :: l =>
    let w := pivot a B l
    (Int.gcdA (read a (B j)) (read a w)) • B j +
      (Int.gcdB (read a (B j)) (read a w)) • w

theorem pivot_dvd (a : I → ℤ) (B : I → I → ℤ) (l : List I) (j : I) (hj : j ∈ l) :
    read a (pivot a B l) ∣ read a (B j) := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    rw [pivot,read_add,read_scale,read_scale,mul_comm (Int.gcdA _ _),mul_comm (Int.gcdB _ _),← Int.gcd_eq_gcd_ab]
    rcases List.mem_cons.mp hj with rfl|h
    · exact Int.gcd_dvd_left _ _
    exact (Int.gcd_dvd_right _ _).trans (ih h)

theorem pivot_null (a b : I → ℤ) (B : I → I → ℤ) (l : List I)
    (h : ∀ i, read b (B i) = 0) : read b (pivot a B l) = 0 := by
  induction l with
  | nil => simp [pivot,read]
  | cons i l ih => rw [pivot,read_add,read_scale,read_scale,h,ih];ring

def update (a : I → ℤ) (B : I → I → ℤ) (l : List I) (j : I) :=
  let w := pivot a B l
  B j - (read a (B j) / read a w) • w

theorem update_null (a : I → ℤ) (B : I → I → ℤ) (l : List I) (j : I) (hj : j ∈ l) :
    read a (update a B l j) = 0 := by
  rw [update,read_sub,read_scale,Int.ediv_mul_cancel (pivot_dvd a B l j hj),sub_self]


end Graviterra.Transfer.IntegralKernel

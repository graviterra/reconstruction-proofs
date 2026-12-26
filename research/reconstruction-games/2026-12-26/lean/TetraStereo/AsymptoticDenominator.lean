module
public import TetraStereo.AsymptoticGenerator
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]


variable [DecidableEq I]

/-- Row denominator and the exact integer row, computed without a choice
of denominator or an appeal to finite generation. -/
def denom (a : I → ℚ) : ℕ := ∏ i, (a i).den
def clearRow (a : I → ℚ) (i : I) : ℤ :=
  (a i).num * ∏ j ∈ univ.erase i, ((a j).den:ℤ)

omit [DecidableEq I] in
theorem denom_pos (a : I → ℚ) : 0 < denom a :=
  prod_pos fun i _ => (a i).den_pos

theorem clearRow_cast (a : I → ℚ) (i : I) :
    (clearRow a i:ℚ) = denom a * a i := by
  unfold clearRow denom
  rw [← mul_prod_erase _ _ (mem_univ i),Nat.cast_mul,Int.cast_mul]
  simp only [Nat.cast_prod,Int.cast_prod,Int.cast_natCast]
  rw [mul_right_comm, mul_comm _ (a i),Rat.mul_den_eq_num]

theorem clearRow_iff (a : I → ℚ) (x : I → ℤ) :
    read (clearRow a) x = 0 ↔ ∑ i, (x i:ℚ)*a i = 0 := by
  have h : (read (clearRow a) x:ℚ) = denom a * ∑ i, (x i:ℚ)*a i := by
    rw [read,Int.cast_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul,clearRow_cast];ring
  have hp : 0 < (denom a:ℚ) := by exact_mod_cast denom_pos a
  rw [← Int.cast_eq_zero (α:=ℚ),h,mul_eq_zero,or_iff_right hp.ne']

variable {R : Type}

/-- Compute redundant but exact integer generators of a rational system. -/
def rational (indices : List I) (rows : List R) (A : R → I → ℚ) :=
  solve indices (rows.map fun j => clearRow (A j))

theorem rational_iff (l : List I) (hi : ∀ j, j ∈ l) (rows : List R) (hr : ∀ j, j ∈ rows)
    (A : R → I → ℚ) (x : I → ℤ) :
    (∀ j, ∑ i, (x i:ℚ)*A j i = 0) ↔
      ∃ z : I → ℤ, x = ∑ k, z k • rational l rows A k := by
  unfold rational;rw [← solve_exact l hi]
  constructor
  · intro h a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact (clearRow_iff _ _).mpr (h j)
  intro h j
  exact (clearRow_iff _ _).mp (h _ (List.mem_map_of_mem (hr j)))


end Graviterra.Transfer.IntegralKernel

module
public import TetraStereo.AsymptoticBezout
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]


theorem update_fix (a t : I → ℤ) (B : I → I → ℤ) (l : List I) (all : ∀ j, j ∈ l)
    (h : read a (∑ j, t j • B j) = 0) :
    (∑ j, t j • update a B l j) = ∑ j, t j • B j := by
  let g := read a (pivot a B l)
  have eq : ∑ j, t j * (read a (B j) / g) = 0 := by
    by_cases z : g = 0
    · simp [z]
    apply mul_right_cancel₀ z
    rw [sum_mul,zero_mul,← h,read_sum]
    exact sum_congr rfl fun j _ => by
      rw [mul_assoc,Int.ediv_mul_cancel (pivot_dvd a B l j (all j))]
  simp only [update,smul_sub,smul_smul,sum_sub_distrib,← sum_smul]
  rw [eq,zero_smul,sub_zero]

variable [DecidableEq I]

/-- Recursive projection onto an integer kernel. One output column per
input variable is enough, including singular matrices and empty systems. -/
def solve (indices : List I) : List (I → ℤ) → I → I → ℤ
  | [] => fun j i => if j = i then 1 else 0
  | r :: t => update r (solve indices t) indices

theorem solve_null (l : List I) (all : ∀ j, j ∈ l)
    (R : List (I → ℤ)) (a) (ha : a ∈ R) (i : I) :
    read a (solve l R i) = 0 := by
  induction R generalizing i with
  | nil => simp at ha
  | cons b R ih =>
    rw [solve]
    rcases List.mem_cons.mp ha with rfl|h
    · exact update_null _ _ _ i (all i)
    have p := pivot_null b a (solve l R) l (fun j => ih h j)
    rw [update,read_sub,read_scale,p,ih h i];ring

theorem solve_fixed (l : List I) (all : ∀ j, j ∈ l)
    (R : List (I → ℤ)) (x : I → ℤ) (h : ∀ a ∈ R, read a x = 0) :
    (∑ i, x i • solve l R i) = x := by
  induction R with
  | nil => rw [solve];exact (pi_eq_sum_univ x).symm
  | cons a R ih =>
    have g := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [solve,update_fix _ _ _ _ all (by rw [g];exact h a List.mem_cons_self),g]

theorem solve_exact (l : List I) (all : ∀ j, j ∈ l) (R : List (I → ℤ)) (x : I → ℤ) :
    (∀ a ∈ R, read a x = 0) ↔ ∃ z : I → ℤ, x = ∑ j, z j • solve l R j := by
  refine ⟨fun h => ⟨x,(solve_fixed l all R x h).symm⟩,?_⟩
  rintro ⟨z,rfl⟩ a ha
  rw [read_sum]
  exact sum_eq_zero fun j _ => by rw [solve_null l all R a ha j,mul_zero]


end Graviterra.Transfer.IntegralKernel

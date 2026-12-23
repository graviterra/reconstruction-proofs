module
public import TetraStereo.Config

@[expose] public section
/-!
# Graviterra · Using minimal representatives on exposed rays
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Criterion
open Finset
open Replication.FiniteBudget
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {N : ℕ} {w : I → J → ℕ} {q : J → ℕ}
set_option maxHeartbeats 900000

omit [Fintype J] in
theorem finD (w : I → J → ℕ) (q : J → ℕ) : (D w q).Finite := by
  have h := ((Set.finite_range w).insert q).insert 0
  exact h.subset (by rintro x (rfl|rfl|⟨i,rfl⟩)
                     · simp
                     · simp
                     · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i,rfl⟩))

theorem lowerFace {A : Set (J → ℕ)} (fin : A.Finite) {x : J → ℕ} (hx : Hull A x)
    (g : J → ℝ) (b : ℝ) (support : ∀ y ∈ A, b ≤ total g y) (zero : total g x = b) :
    Hull {y | y ∈ A ∧ total g y = b} x := by
  intro f a ha
  let scale (y : J → ℕ) := (a-total f y)/(total g y-b)
  obtain ⟨M,hM⟩ := (fin.image scale).bddAbove
  have computeTotal (y : J → ℕ) :
      total (fun j => f j + M*g j) y = total f y + M * total g y := by
    simp only [total,mul_add,sum_add_distrib,Finset.mul_sum]
    exact congrArg _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have res : a + M*b ≤ total (fun j => f j + M*g j) x := by
    apply hx
    intro y hy
    rw [computeTotal]
    rcases (support y hy).eq_or_lt with e|lt
    · rw [←e]
      exact add_le_add_left (ha y ⟨hy,e.symm⟩) _
    have val : (a-total f y)/(total g y-b) ≤ M := hM ⟨y,hy,rfl⟩
    linarith only [(div_le_iff₀ (sub_pos.mpr lt)).mp val]
  rw [computeTotal,zero] at res
  linarith

theorem each_le {A : Set (J → ℕ)} {x z : J → ℕ} (hx : Hull A x)
    (ok : ∀ y ∈ A, y = 0 ∨ y = z) : x ≤ z := by
  intro j
  let f : J → ℝ := fun k => if j = k then -1 else 0
  have computeTotal (y : J → ℕ) : total f y = -(y j:ℝ) := by simp [f,total]
  have res : -(z j:ℝ) ≤ total f x := by
    apply hx
    intro y hy
    rw [computeTotal]
    rcases ok y hy with rfl|rfl <;> simp
  rw [computeTotal,neg_le_neg_iff] at res
  exact_mod_cast res

theorem le_same {x z : J → ℕ} (le : x ≤ z) (back : cost z ≤ cost x) : x = z := by
  funext j
  by_contra h
  have t : cost x < cost z :=
    sum_lt_sum (fun i _ => le i) ⟨j,mem_univ j,lt_of_le_of_ne (le j) h⟩
  exact t.not_ge back

theorem total_shift (f : J → ℝ) (a : ℝ) (x : J → ℕ) :
    total (fun j => f j - a) x = total f x - a * (cost x : ℝ) := by
  simp only [total,cost,mul_sub,sum_sub_distrib,Nat.cast_sum,Finset.mul_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)

theorem total_neg_one (x : J → ℕ) : total (fun _ => -1) x = -(cost x : ℝ) := by
  simp [total,cost]

theorem on_ray {x : J → ℕ} {g : I → J → ℝ}
    (hx : Hull (D w q) x) (pos : 0 < cost x) (pri : ∀ i, 0 < cost (w i))
    (zero : ∀ i, total (g i) (w i) = 0)
    (cross : ∀ i j, i ≠ j → 0 < total (g i) (w j)) (wins : ∀ i, 0 < total (g i) q)
    (i : I) (zi : total (g i) x = 0) :
    x ≤ w i ∧ ∀ j, j ≠ i → 0 < total (g j) x := by
  have sp : ∀ y ∈ D w q, 0 ≤ total (g i) y := by
    rintro y (rfl|rfl|⟨k,rfl⟩)
    · simp [total]
    · exact (wins i).le
    by_cases e : i = k
    · subst k; exact (zero i).ge
    exact (cross i k e).le
  have hh := lowerFace (finD w q) hx _ _ sp zi
  have only : ∀ y ∈ {y | y ∈ D w q ∧ total (g i) y = 0}, y = 0 ∨ y = w i := by
    rintro y ⟨(rfl|rfl|⟨k,rfl⟩),e⟩
    · exact Or.inl rfl
    · exact False.elim ((wins i).ne' e)
    by_cases ne : i = k
    · subst k; exact Or.inr rfl
    exact False.elim ((cross i k ne).ne' e)
  refine ⟨each_le hh only,?_⟩
  intro j ne
  let a := total (g j) (w i) / (cost (w i):ℝ)
  have pi : (0:ℝ) < cost (w i) := by exact_mod_cast pri i
  have ap : 0 < a := div_pos (cross j i ne) pi
  have lo : 0 ≤ total (fun k => g j k - a) x := by
    apply hh
    intro y hy
    rcases only y hy with rfl|rfl
    · simp [total]
    rw [total_shift,show a * (cost (w i):ℝ) = _ from div_mul_cancel₀ _ pi.ne',sub_self]
  rw [total_shift] at lo
  have pc : (0:ℝ) < cost x := by exact_mod_cast pos
  linarith only [lo,mul_pos ap pc]

end Graviterra.Criterion


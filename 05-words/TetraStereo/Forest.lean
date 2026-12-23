module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional and unconditional order costs from nested laws

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The input consists of a finite sample law, the realised counts, nested
conditional moments and local credit inequalities. Edges outside the
graph are represented by zero entries. The maximum ratio argument
proves the expectation bounds simultaneously, even without an
assumption of acyclicity. The existence of the local credits and
the construction of the law are separate problems.
-/

noncomputable section
open Finset
namespace Graviterra.Delay

private theorem ratio {I : Type*} [Fintype I]
    (q p u A : I → I → ℝ) (b : I → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ 1)
    (hu : ∀ i j, 0 ≤ u i j) (hn : ∀ i j, p i j = 0 → u i j = 0)
    (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i)
    (law : ∀ i j, u i j = p i j * b i +
      ∑ k, q k i * (max 0 (p k i + p i j - 1) / p k i * u k i))
    (credit : ∀ i j, 0 < p i j → b i +
      (∑ k, if 1 - p i j < p k i then q k i * (p k i * A k i) else 0) ≤ A i j) :
    ∀ i j, u i j ≤ p i j * A i j := by
  intro i j
  let r : I × I → ℝ := fun a => u a.1 a.2 / (p a.1 a.2 * A a.1 a.2)
  obtain ⟨⟨s,t⟩,_,high⟩ := exists_max_image univ r ⟨(i,j),mem_univ _⟩
  let M := r (s,t)
  have bound (a d : I) : u a d ≤ M * (p a d * A a d) := by
    rcases (hp a d).1.eq_or_lt with h|h
    · rw [hn a d h.symm,←h,zero_mul,mul_zero]
    · exact (div_le_iff₀ (mul_pos h (hA a d))).mp (high (a,d) (mem_univ _))
  suffices c : M ≤ 1 from (bound i j).trans
    (mul_le_of_le_one_left (mul_nonneg (hp i j).1 (hA i j).le) c)
  by_contra! hm
  have ps : 0 < p s t := by
    rcases (hp s t).1.eq_or_lt with h|h
    · simp [M,r,←h] at hm
      exact (zero_lt_one.not_gt hm).elim
    · exact h
  have pM := mul_pos ps (zero_lt_one.trans hm)
  have N (k : I) :
      q k s * (max 0 (p k s + p s t - 1) / p k s * u k s) ≤
      p s t * M * (if 1 - p s t < p k s then q k s * (p k s * A k s) else 0) := by
    split
    next h =>
      have pk : 0 < p k s := lt_of_le_of_lt (sub_nonneg.mpr (hp s t).2) h
      have L : max 0 (p k s + p s t - 1) / p k s ≤ p s t := by
        apply (div_le_iff₀ pk).mpr
        apply max_le (mul_pos ps pk).le
        linarith [mul_nonneg (sub_nonneg.mpr (hp k s).2) (sub_nonneg.mpr (hp s t).2)]
      calc
        _ ≤ q k s * (p s t * (M * (p k s * A k s))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul L (bound k s) (hu k s) ps.le) (hq k s)
        _ = _ := by ring
    next h =>
      rw [max_eq_left (by linarith : p k s + p s t - 1 ≤ 0)]
      simp
  have ex : M * (p s t * A s t) = u s t :=
    div_mul_cancel₀ _ (mul_pos ps (hA s t)).ne'
  have cmp := sum_le_sum (s := univ) (fun k _ => N k)
  rw [← mul_sum] at cmp
  have pos := mul_pos (mul_pos ps (hb s)) (sub_pos.mpr hm)
  linarith only [ex,law s t,cmp,pos,mul_le_mul_of_nonneg_left (credit s t ps) pM.le]

/-- Expected cost estimates for a finite joint law. The nested input
is a mixed moment identity. For arrow indicators it follows from
nested incoming events and conditional independence across the edge.
It also covers zero-probability arrows. -/
public theorem nested_costs {I Ω : Type*} [Fintype I] [Fintype Ω]
    (q : I → I → ℕ) (b t : I → ℝ) (A : I → I → ℝ)
    (m : Ω → ℝ) (e : Ω → I → I → ℝ) (x : Ω → I → ℝ)
    (hb : ∀ i, 0 < b i) (hA : ∀ i j, 0 < A i j)
    (nm : ∀ a, 0 ≤ m a) (mass : ∑ a, m a = 1)
    (he : ∀ a i j, 0 ≤ e a i j ∧ e a i j ≤ 1)
    (nx : ∀ a i, 0 ≤ x a i)
    (law : ∀ a i, m a ≠ 0 → x a i = b i + ∑ k, (q k i : ℝ) * (e a k i * x a k)) :
    let p := fun i j => ∑ a, m a * e a i j
    let u := fun i j => ∑ a, m a * (e a i j * x a i)
    (∀ k i j, 0 < q k i → ∑ a, m a * (e a i j * (e a k i * x a k)) =
      max 0 (p k i + p i j - 1) / p k i * u k i) →
    (∀ i j, 0 < p i j → b i +
      (∑ k, if 1 - p i j < p k i then (q k i : ℝ) * (p k i * A k i) else 0) ≤ A i j) →
    (∀ i, b i + ∑ k, (q k i : ℝ) * (p k i * A k i) ≤ t i) →
    (∀ i j, u i j ≤ p i j * A i j) ∧ (∀ i, ∑ a, m a * x a i ≤ t i) := by
  intro p u nested credit total
  have term (a : Ω) (i j : I) := mul_nonneg (nm a) (he a i j).1
  have hp (i j : I) : 0 ≤ p i j ∧ p i j ≤ 1 := by
    refine ⟨sum_nonneg (fun a _ => term a i j),?_⟩
    exact le_trans (sum_le_sum (fun a _ =>
      mul_le_of_le_one_right (nm a) (he a i j).2)) mass.le
  have hu (i j : I) : 0 ≤ u i j := sum_nonneg (fun a _ =>
    mul_nonneg (nm a) (mul_nonneg (he a i j).1 (nx a i)))
  have hn (i j : I) (h : p i j = 0) : u i j = 0 := by
    have z := (sum_eq_zero_iff_of_nonneg (fun a _ => term a i j)).mp h
    exact sum_eq_zero (fun a ha => by rw [← mul_assoc,z a ha,zero_mul])
  have recu (i j : I) : u i j = p i j * b i +
      ∑ k, (q k i : ℝ) * (max 0 (p k i + p i j - 1) / p k i * u k i) := by
    calc
      _ = ∑ a, m a * (e a i j * (b i + ∑ k, (q k i : ℝ) * (e a k i * x a k))) := by
        exact sum_congr rfl (fun a _ => by by_cases h : m a = 0 <;> [simp [h]; rw [← law a i h]])
      _ = _ := by
        simp only [mul_add,mul_sum,sum_add_distrib]
        congr 1
        · simp only [p,sum_mul,mul_assoc]
        · rw [sum_comm]
          exact sum_congr rfl (fun k _ => by
            by_cases h : q k i = 0
            · simp [h]
            rw [← nested k i j (Nat.pos_of_ne_zero h),mul_sum]
            exact sum_congr rfl (fun a _ => by ring))
  have bound := ratio (fun i j => (q i j : ℝ)) p u A b
    (fun i j => Nat.cast_nonneg _) hp hu hn hA hb recu credit
  refine ⟨bound,fun i => ?_⟩
  calc
    _ = ∑ a, m a * (b i + ∑ k, (q k i : ℝ) * (e a k i * x a k)) :=
      sum_congr rfl (fun a _ => by by_cases h : m a = 0 <;> [simp [h]; rw [← law a i h]])
    _ = b i + ∑ k, (q k i : ℝ) * u k i := by
      simp only [mul_add,mul_sum,sum_add_distrib]
      rw [← sum_mul,mass,one_mul,sum_comm]
      congr 1
      exact sum_congr rfl (fun k _ => by
        simp only [u,mul_sum]
        exact sum_congr rfl (fun a _ => by ring))
    _ ≤ _ := le_trans (add_le_add_right (sum_le_sum (fun k _ =>
      mul_le_mul_of_nonneg_left (bound k i) (Nat.cast_nonneg _))) _) (total i)

end Graviterra.Delay

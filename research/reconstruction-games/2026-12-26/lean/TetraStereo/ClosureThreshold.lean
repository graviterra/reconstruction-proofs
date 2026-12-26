module
public import TetraStereo.ClosureDoubling
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section
/-!
# Graviterra • One charged layer and integer threshold costs

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

All rows are required to see a loss. A left obstruction at r and a
strictly positive neutral vector give matching inverse-gap bounds.
-/

noncomputable section
namespace Graviterra.Capped
open Finset
open scoped Classical
variable {D E : Type} {P N : E → Set D} {r t : ℝ}

def Positive [Fintype E] (P N : E → Set D) (t : ℝ) :=
  ∃ x : E → ℝ, (∀ e, 0 ≤ x e) ∧ ∀ a, 0 < ∑ e, x e * rowGap P N t a e

variable [Fintype E]

theorem rounding (ht : 0 ≤ t) (x : E → ℝ) (nonneg : ∀ e, 0 ≤ x e)
    (slack : ∀ a, 1 + (Fintype.card E : ℝ) ≤ ∑ e, x e * rowGap P N t a e) :
    ∃ k : ℕ, Feasible Set.univ (rowGap P N t) (fun _ => 1) k ∧ (k : ℝ) ≤ ∑ e, x e := by
  let y (e : E) := ⌊x e⌋₊
  refine ⟨∑ e, y e,⟨y,le_rfl,?_⟩,?_⟩
  · intro a _
    have loss (e : E) :
        x e * rowGap P N t a e ≤ (y e : ℝ) * rowGap P N t a e + 1 := by
      have le : (y e : ℝ) ≤ x e := Nat.floor_le (nonneg e)
      have lt : x e < (y e : ℝ) + 1 := Nat.lt_floor_add_one _
      unfold rowGap
      split_ifs <;> linarith [mul_nonneg (sub_nonneg.mpr le) ht]
    have sum := sum_le_sum (s := univ) (fun e _ => loss e)
    rw [sum_add_distrib] at sum
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at sum
    linarith [slack a]
  · rw [Nat.cast_sum]
    exact sum_le_sum fun e _ => Nat.floor_le (nonneg e)

variable [Fintype D] [Nonempty D]

theorem integral_positive (ht : 0 ≤ t) :
    (∃ k, Feasible Set.univ (rowGap P N t) (fun _ => 1) k) ↔ Positive P N t := by
  constructor
  · rintro ⟨_,x,_,win⟩
    exact ⟨fun e => x e,fun _ => Nat.cast_nonneg _,fun a => lt_of_lt_of_le zero_lt_one (win a trivial)⟩
  · rintro ⟨x,nx,pos⟩
    let m (a : D) := ∑ e, x e * rowGap P N t a e
    obtain ⟨a,_,ha⟩ := (univ : Finset D).exists_min_image m univ_nonempty
    let s := (1 + (Fintype.card E : ℝ)) / m a
    have hp : 0 < m a := pos a
    have ns : 0 ≤ s := div_nonneg (by positivity) hp.le
    have slack (b : D) : 1 + (Fintype.card E : ℝ) ≤ ∑ e, (s*x e) * rowGap P N t b e := by
      simp only [mul_assoc,← mul_sum]
      exact le_trans (div_mul_cancel₀ _ hp.ne').ge
        (mul_le_mul_of_nonneg_left (ha b (mem_univ _)) ns)
    obtain ⟨k,w,_⟩ := rounding ht _ (fun e => mul_nonneg ns (nx e)) slack
    exact ⟨k,w⟩

def Boundary (P N : E → Set D) (r : ℝ) : Prop :=
  ¬ Positive P N r ∧ (∀ e, Disjoint (P e) (N e)) ∧
    (∀ a, ∃ e, a ∈ N e) ∧ ∃ y : E → ℝ, (∀ e, 0 < y e) ∧
      ∀ a, 0 ≤ ∑ e, y e * rowGap P N r a e

theorem obstruct (x : D → ℝ) (hx : ∀ a, 0 < x a)
    (left : ∀ e, (∑ a, x a * rowGap P N r a e) ≤ 0) : ¬ Positive P N r := by
  rintro ⟨y,hy,win⟩
  have pos : 0 < ∑ a, x a * ∑ e, y e * rowGap P N r a e :=
    sum_pos (fun a _ => mul_pos (hx a) (win a)) univ_nonempty
  simp only [mul_sum] at pos
  rw [sum_comm] at pos
  exact pos.not_ge (sum_nonpos fun e _ => by
    simp only [mul_left_comm (x _) (y e),← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (hy e) (left e))

omit [Fintype D] [Nonempty D] in
theorem gap_lower (h : ¬ Positive P N r) {k : ℕ}
    (win : Feasible Set.univ (rowGap P N t) (fun _ => 1) k) :
    t < r ∧ 1 ≤ (r-t) * k := by
  obtain ⟨x,sz,wt⟩ := win
  have small : ∃ a, (∑ e, (x e : ℝ) * rowGap P N r a e) ≤ 0 := by
    by_contra! pos
    exact h ⟨_,fun e => Nat.cast_nonneg (x e),pos⟩
  obtain ⟨a,ha⟩ := small
  have lt : t < r := by
    by_contra! ge
    have comp : (∑ e, (x e : ℝ) * rowGap P N t a e) ≤ ∑ e, (x e : ℝ) * rowGap P N r a e := by
      apply sum_le_sum
      intro e _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold rowGap
      split_ifs <;> linarith
    linarith [wt a trivial]
  have each (e : E) :
      (x e : ℝ) * rowGap P N t a e ≤ (x e : ℝ) * rowGap P N r a e + (r-t)*x e := by
    unfold rowGap
    split_ifs <;> linarith [mul_nonneg (sub_nonneg.mpr lt.le) (Nat.cast_nonneg (α := ℝ) (x e))]
  have estimate := sum_le_sum (s := univ) (fun e _ => each e)
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum] at estimate
  exact ⟨lt,le_trans (by linarith [wt a trivial])
    (mul_le_mul_of_nonneg_left (show (↑(∑ e, x e) : ℝ) ≤ k by exact_mod_cast sz)
      (sub_nonneg.mpr lt.le))⟩

variable [Nonempty E]

omit [Fintype D] [Nonempty D] in
theorem gap_upper (h : Boundary P N r) :
    ∃ B : ℝ, 0 < B ∧ ∀ t, 0 ≤ t → t < r →
      ∃ k, Feasible Set.univ (rowGap P N t) (fun _ => 1) k ∧ (r-t)*k ≤ B := by
  obtain ⟨_,apart,loss,y,hy,neutral⟩ := h
  obtain ⟨u,_,hu⟩ := (univ : Finset E).exists_min_image y univ_nonempty
  let b := (1 + (Fintype.card E : ℝ)) / y u
  have hb : 0 < b := div_pos (by positivity) (hy u)
  refine ⟨b * ∑ e, y e,mul_pos hb (sum_pos (fun e _ => hy e) univ_nonempty),?_⟩
  intro t ht lt
  let s := b / (r-t)
  have hs : 0 < s := div_pos hb (sub_pos.mpr lt)
  have eq : (r-t)*s = b := mul_div_cancel₀ b (sub_pos.mpr lt).ne'
  have slack (a : D) : 1 + (Fintype.card E : ℝ) ≤ ∑ e, s * y e * rowGap P N t a e := by
    obtain ⟨w,hw⟩ := loss a
    have no : a ∉ P w := fun ha => Set.disjoint_left.mp (apart w) ha hw
    have each (e : E) :
        y e * rowGap P N r a e + (if e = w then (r-t)*y u else 0) ≤ y e * rowGap P N t a e := by
      by_cases ee : e = w
      · subst e
        simp [rowGap,no,hw]
        linarith [mul_le_mul_of_nonneg_left (hu w (mem_univ _)) (sub_nonneg.mpr lt.le)]
      · rw [ite_eq_right ee,add_zero]
        apply mul_le_mul_of_nonneg_left _ (hy e).le
        unfold rowGap
        split_ifs <;> linarith
    have estimate := sum_le_sum (s := univ) (fun e _ => each e)
    rw [sum_add_distrib] at estimate
    simp only [sum_ite_eq',mem_univ,ite_true] at estimate
    have le : (r-t) * y u ≤ ∑ e, y e * rowGap P N t a e := by linarith [neutral a]
    simp only [mul_assoc,← mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left le hs.le)
    rw [← mul_assoc,mul_comm s,eq]
    exact (div_mul_cancel₀ _ (hy u).ne').ge
  obtain ⟨k,w,cost⟩ := rounding ht _ (fun e => (mul_pos hs (hy e)).le) slack
  refine ⟨k,w,(mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr lt.le)).trans ?_⟩
  rw [← mul_sum,← mul_assoc,eq]

omit [Nonempty D] in
theorem all_rivals_threshold (h : Boundary P N r)
    (hp : ∀ e, (P e).Nonempty) (hn : ∀ e, (N e).Nonempty) :
    ∃ (C : Set (Option (Double.Row D E)) → Set (Option (Double.Row D E))) (B : ℝ),
      Closed C ∧ 0 < B ∧ ∀ t, 0 ≤ t →
      (∀ n, Double.Guarantee C t n → t < r ∧ 1 ≤ (r-t)*n) ∧
      (t < r → ∃ n, Double.Guarantee C t n ∧ (r-t)*n ≤ B) := by
  obtain ⟨C,cl,imp⟩ := Double.simulate h.2.1 hp hn
  obtain ⟨B,positive,wit⟩ := gap_upper h
  refine ⟨C,B+B,cl,by linarith,fun t ht => ⟨fun n w => gap_lower h.1 ((imp t ht n).1 w),?_⟩⟩
  intro lt
  obtain ⟨n,win,cost⟩ := wit t ht lt
  exact ⟨n+n,(imp t ht n).2 win,by rw [Nat.cast_add,mul_add];linarith⟩

end Graviterra.Capped

module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-!
# Graviterra · The sharp factor of two
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Use coordinates x,y,z,t for the count vector (x+z,y+z,z,t).
Its cost is x+y+3z+t. The common four signed rows have envelope C.
The remaining pair has envelope |x+y| or |x-y|. For a signed common
row to win strictly, the two projections must have its prescribed signs,
and C must beat the extra pair. For an extra row to win strictly, its value must
be positive and beat C. The span test is triviality of the annihilator.
-/
namespace Graviterra.Double

def legal (n x y z t : ℤ) : Prop :=
  0 ≤ x+z ∧ 0 ≤ y+z ∧ 0 ≤ z ∧ 0 ≤ t ∧ 1 ≤ x+y+3*z+t ∧ x+y+3*z+t ≤ n

def C (n b x y : ℤ) : ℤ := 2*n*(|x|+|y|)-2*b

def full (P : ℤ → ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ a b c d : ℝ, (∀ x y z t, P x y z t →
    a*x + b*y + c*z + d*t = 0) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

/-- Before cost 2n both lists have the same maxima. A separating
word has x=y=1, z=0 and t=2n-2. No extra row wins strictly before cost n.
The extra rows tie when x=y=0, including at the fourth unit word. -/
theorem cutoff (n : ℤ) (hn : 12 ≤ n) :
    (∀ x y b : ℤ, b < 2*n →
      max (C n b x y) |x+y| = max (C n b x y) |x-y|) ∧
    (legal (2*n) 1 1 0 (2*n-2) ∧
      max (C n (2*n) 1 1) |(1:ℤ)+1| = 2 ∧ max (C n (2*n) 1 1) |(1:ℤ)-1| = 0) ∧
    (∀ x y b : ℤ, b < n → 0 < |x| + |y| →
      |x+y| ≤ C n b x y ∧ |x-y| ≤ C n b x y) := by
  have dom (x y b : ℤ) (h : |x| + |y| ≤ C n b x y) :
      |x+y| ≤ C n b x y ∧ |x-y| ≤ C n b x y :=
    ⟨(abs_add_le x y).trans h,(abs_sub x y).trans h⟩
  refine ⟨?_,?_,?_⟩
  · intro x y b hb
    by_cases big : 2 ≤ |x|+|y|
    · have h : |x|+|y| ≤ C n b x y := by
        unfold C
        nlinarith [mul_nonneg (show 0 ≤ 2*n-1 by omega) (sub_nonneg.mpr big)]
      rw [max_eq_left (dom x y b h).1,max_eq_left (dom x y b h).2]
    have e : |x+y| = |x-y| := by
      simp only [abs_eq_max_neg] at big ⊢
      omega
    rw [e]
  · have e : C n (2*n) 1 1 = 0 := by simp [C]; ring
    rw [e]
    norm_num [legal]
    omega
  · intro x y b hb h
    apply dom
    unfold C
    nlinarith [mul_nonneg (show 0 ≤ 2*n-1 by omega) (show 0 ≤ |x|+|y|-1 by omega)]

/-- Every common row has strictly winning directions spanning all four coordinates
by budget n, simultaneously in both lists. -/
theorem common (n s u : ℤ) (hn : 12 ≤ n) (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) :
    let P (x y z t : ℤ) := legal n x y z t ∧ 0 < s*x ∧ 0 < u*y ∧
      |x|+|y| < C n (x+y+3*z+t) x y
    (∃ x y z t, P x y z t) ∧ full P := by
  intro P
  have win (x y z t : ℤ) (h : legal n x y z t) (hx : 0 < s*x) (hy : 0 < u*y) :
      P x y z t := by
    refine ⟨h,hx,hy,?_⟩
    have e : 2 ≤ |x|+|y| := by
      have xn : x ≠ 0 := by intro z; simp [z] at hx
      have yn : y ≠ 0 := by intro z; simp [z] at hy
      simp only [abs_eq_max_neg]
      omega
    unfold C
    nlinarith [h.2.2.2.2.2,mul_nonneg (show 0 ≤ 2*n-1 by omega) (sub_nonneg.mpr e)]
  have a₀ : P (2*s) (2*u) 2 0 := by
    apply win <;> rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> (try unfold legal) <;> omega
  have a₁ : P (2*s+1) (2*u) 2 0 := by
    apply win <;> rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> (try unfold legal) <;> omega
  have a₂ : P (2*s) (2*u+1) 2 0 := by
    apply win <;> rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> (try unfold legal) <;> omega
  have a₃ : P (2*s-1) (2*u-1) 3 0 := by
    apply win <;> rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> (try unfold legal) <;> omega
  have a₄ : P (2*s) (2*u) 2 1 := by
    apply win <;> rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> (try unfold legal) <;> omega
  refine ⟨⟨_,_,_,_,a₀⟩,?_⟩
  intro a b c d h
  have h₀ := h _ _ _ _ a₀
  have h₁ := h _ _ _ _ a₁
  have h₂ := h _ _ _ _ a₂
  have h₃ := h _ _ _ _ a₃
  have h₄ := h _ _ _ _ a₄
  push_cast at h₀ h₁ h₂ h₃ h₄
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Each extra sign pair has a strict win and full tight rank by cost n.
The signs coincide in the first list and are opposite in the second. -/
theorem extra (n s u : ℤ) (hn : 12 ≤ n) (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) :
    (∃ x y z t : ℤ, legal n x y z t ∧ 0 < s*x + u*y ∧
      C n (x+y+3*z+t) x y < s*x + u*y) ∧
    full (fun x y z t => legal n x y z t ∧ 0 ≤ s*x + u*y ∧
      C n (x+y+3*z+t) x y ≤ s*x + u*y) := by
  have hx : C n (s+0+3*2+(n-6-s)) s 0 = 0 := by
    rw [show s+0+3*2+(n-6-s) = n by omega]
    rcases hs with rfl|rfl <;> norm_num [C]
  have hy : C n (0+u+3*2+(n-6-u)) 0 u = 0 := by
    rw [show 0+u+3*2+(n-6-u) = n by omega]
    rcases hu with rfl|rfl <;> norm_num [C]
  have vx : legal n s 0 2 (n-6-s) ∧ 0 < s*s + u*0 := by
    rcases hs with rfl|rfl <;> simp only [legal,mul_zero] <;> omega
  have vy : legal n 0 u 2 (n-6-u) ∧ 0 < s*0 + u*u := by
    rcases hu with rfl|rfl <;> simp only [legal,mul_zero] <;> omega
  refine ⟨⟨_,_,_,_,vx.1,vx.2,hx.trans_lt vx.2⟩,?_⟩
  intro a b c d h
  have hz := h 0 0 1 0 (by norm_num [legal,C]; omega)
  have ht := h 0 0 0 1 (by norm_num [legal,C]; omega)
  simp at hz ht
  have ha := h s 0 2 (n-6-s) ⟨vx.1,vx.2.le,hx.trans_le vx.2.le⟩
  have hb := h 0 u 2 (n-6-u) ⟨vy.1,vy.2.le,hy.trans_le vy.2.le⟩
  refine ⟨?_,?_,hz,ht⟩
  · rcases hs with rfl|rfl <;> simpa [hz,ht] using ha
  · rcases hu with rfl|rfl <;> simpa [hz,ht] using hb

/-- In either list the signed common winner is unique, and every
extra term lies strictly below it. -/
theorem sign_winner (n b x y s u : ℤ) (hn : 0 < n)
    (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1)
    (hx : 0 < s*x) (hy : 0 < u*y) (gap : |x|+|y| < C n b x y) :
    2*n*(s*x+u*y)-2*b = C n b x y ∧
    (∀ r t : ℤ, (r = 1 ∨ r = -1) → (t = 1 ∨ t = -1) → (r,t) ≠ (s,u) →
       2*n*(r*x+t*y)-2*b < C n b x y) ∧
    |x+y| < C n b x y ∧ |x-y| < C n b x y := by
  have ex : s*x = |x| := by
    rw [abs_eq_max_neg]
    rcases hs with rfl|rfl <;> omega
  have ey : u*y = |y| := by
    rw [abs_eq_max_neg]
    rcases hu with rfl|rfl <;> omega
  refine ⟨by rw [ex,ey]; rfl,?_,(abs_add_le _ _).trans_lt gap,(abs_sub _ _).trans_lt gap⟩
  intro r t hr ht ne
  unfold C
  rw [sub_lt_sub_iff_right]
  apply mul_lt_mul_of_pos_left _ (show 0 < 2*n by omega)
  simp only [Prod.mk.injEq,Ne] at ne
  rcases hs with rfl|rfl <;> rcases hu with rfl|rfl <;> rcases hr with rfl|rfl <;>
    rcases ht with rfl|rfl <;> omega

end Graviterra.Double


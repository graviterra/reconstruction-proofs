module
public import TetraStereo.SmallPadded

@[expose] public section
/-! Graviterra · Rational arithmetic with explicit numerator and denominator bounds. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


def Bits {m : ℕ} (S : Scale m) (k : ℕ) (q : ℚ) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ |(a:ℝ)| ≤ S.w k ∧ |(b:ℝ)| ≤ S.w k ∧ q = (a:ℚ)/b

namespace Bits
variable {m l : ℕ} {S : Scale m} {q r : ℚ}

theorem bump (h : Bits S k q) (hl : k ≤ l) : Bits S l q := by
  obtain ⟨a,b,hb,ha,hb',hq⟩ := h
  exact ⟨a,b,hb,ha.trans (S.mono hl),hb'.trans (S.mono hl),hq⟩

theorem integer {a : ℤ} (h : |(a:ℝ)| ≤ S.w k) : Bits S k a :=
  ⟨a,1,by decide,h,by simpa using S.one k,by simp⟩

theorem zero (S : Scale m) (k : ℕ) : Bits S k 0 := by
  simpa using integer (S := S) (k := k) (a := 0) (by simp [(S.pos _).le])

theorem one (S : Scale m) (k : ℕ) : Bits S k 1 := by
  simpa using integer (S := S) (k := k) (a := 1) (by simp [S.one _])

theorem two (S : Scale m) (k : ℕ) : Bits S k 2 := by
  simpa using integer (S := S) (k := k) (a := 2) (by simpa using S.lo k)

theorem neg (h : Bits S k q) : Bits S k (-q) := by
  obtain ⟨a,b,hb,ha,hb',hq⟩ := h
  exact ⟨-a,b,hb,by simpa using ha,hb',by simp [hq,neg_div]⟩

theorem mul (h : Bits S k q) (g : Bits S k r) : Bits S (k+1) (q*r) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := h
  obtain ⟨c,d,hd,hc,hd',rfl⟩ := g
  exact ⟨a*c,b*d,mul_ne_zero hb hd,by rw [Int.cast_mul,abs_mul];exact S.mul ha hc (abs_nonneg _),
    by rw [Int.cast_mul,abs_mul];exact S.mul hb' hd' (abs_nonneg _),
    by rw [Int.cast_mul,Int.cast_mul,div_mul_div_comm]⟩

theorem inv (h : Bits S k q) : Bits S k q⁻¹ := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := h
  by_cases h : a = 0
  · simpa [h] using zero S k
  exact ⟨b,a,h,hb',ha,by rw [inv_div]⟩

theorem div (h : Bits S k q) (g : Bits S k r) : Bits S (k+1) (q/r) := by
  rw [div_eq_mul_inv];exact h.mul g.inv

theorem add (h : Bits S k q) (g : Bits S k r) : Bits S (k+1) (q+r) := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := h
  obtain ⟨c,d,hd,hc,hd',rfl⟩ := g
  refine ⟨a*d+b*c,b*d,mul_ne_zero hb hd,?_,?_,?_⟩
  · rw [Int.cast_add,Int.cast_mul,Int.cast_mul]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    apply le_trans (add_le_add (mul_le_mul ha hd' (abs_nonneg _) (S.pos _).le)
      (mul_le_mul hb' hc (abs_nonneg _) (S.pos _).le))
    rw [←two_mul,←mul_assoc]
    exact S.product k
  · rw [Int.cast_mul,abs_mul];exact S.mul hb' hd' (abs_nonneg _)
  · push_cast
    field_simp

theorem sub (h : Bits S k q) (g : Bits S k r) : Bits S (k+1) (q-r) := by
  rw [sub_eq_add_neg];exact h.add g.neg

theorem of_den {d : ℕ} (h : Den d q) (hp : 0 < d)
    (hd : (d:ℝ) ≤ S.w k) (hq : |(q:ℝ)| ≤ S.w k) : Bits S (k+1) q := by
  obtain ⟨z,hz⟩ := h
  have ht : (d:ℝ) * (q:ℝ) = z := by exact_mod_cast hz
  refine ⟨z,d,by positivity,?_,?_,?_⟩
  · rw [←ht,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact S.mul hd hq (abs_nonneg _)
  · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact hd.trans (S.mono (by omega))
  · rw [Int.cast_natCast,←hz,mul_div_cancel_left₀ _ (by positivity)]

end Bits

theorem Grid.bits {D : Mat n ℚ} (h : Grid B k D) (i j) : Bits B (k+1) (D i j) := by
  obtain ⟨d,hp,hd,hq⟩ := h.2
  exact Bits.of_den (hq i j) hp hd (h.1 i j)

end Graviterra.Absorption.Small

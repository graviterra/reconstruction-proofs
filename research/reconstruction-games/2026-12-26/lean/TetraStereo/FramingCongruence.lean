module
public import TetraStereo.SpectralTwoCarry
public import Mathlib.RingTheory.Coprime.Lemmas
/-! # Graviterra · The signed-digit kernel of the congruence construction in TWO (6)

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
namespace Graviterra.Isolation.Framing

theorem congruence {k l : ℕ} {N : ℤ} {p y : Fin k → ℤ} {z : Fin l → ℤ}
    {b : Fin k → Fin l → ℤ} (hN : 0 < N) (hz : ∀ i, |z i| < N)
    (hp : ∀ i, 0 < p i) (hc : ∀ i j, i ≠ j → IsCoprime (p i) (p j))
    (hl : N^l ≤ ∏ i, p i) (hb : ∀ i t, p i ∣ N^t.val - b i t) :
    (∀ i, p i * y i + ∑ t, b i t*z t = 0) ↔ (∀ i, y i = 0) ∧ ∀ t, z t = 0 := by
  constructor
  · intro e
    have h : (∏ i, p i) ∣ ∑ t, N^t.val*z t := by
      apply Fintype.prod_dvd_of_coprime (s:=p) (fun i j hij => hc i j hij)
      intro i
      have he : p i ∣ ∑ t, (N^t.val-b i t)*z t :=
        dvd_sum fun t _ => dvd_mul_of_dvd_left (hb i t) _
      simp only [sub_mul,sum_sub_distrib] at he
      rw [eq_neg_of_add_eq_zero_right (e i),sub_neg_eq_add] at he
      exact (dvd_add_left (dvd_mul_right (p i) (y i))).mp he
    have hd : (∑ t, N^t.val*z t) = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by have := abs_lt.mp (bounded_sum N hN z hz);omega)
    have he := radix hN z hz hd
    refine ⟨fun i => ?_,he⟩
    have hi := e i
    simp only [he,mul_zero,sum_const_zero,add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hp i).ne'
  rintro ⟨hy,hz⟩ i
  simp [hy,hz]

end Graviterra.Isolation.Framing


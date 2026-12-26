module
public import TetraStereo.SmallTrack

@[expose] public section
/-!
# Graviterra · Encoding budgets

Every fixed stage has exponent polynomial in the dimension and input height.
-/

noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix

/-- A scale grows by at least the powers required for a determinant estimate. -/
structure Scale (m : ℕ) where
  w : ℕ → ℝ
  lo : ∀ i, 2 ≤ w i
  dim : ∀ i, (m : ℝ) ≤ w i
  up : ∀ i, (w i)^(8*(m+1)) ≤ w (i+1)

namespace Scale
variable {m i j : ℕ} (B : Scale m)
theorem pos (i : ℕ) : 0 < B.w i := by linarith [B.lo i]
theorem one (i : ℕ) : 1 ≤ B.w i := by linarith [B.lo i]
theorem power {k : ℕ} (i : ℕ) (hk : k ≤ 8*(m+1)) : B.w i ^ k ≤ B.w (i+1) :=
  (pow_le_pow_right₀ (B.one i) hk).trans (B.up i)
theorem mono : Monotone B.w := monotone_nat_of_le_succ fun i =>
  (le_self_pow₀ (B.one i) (show 1 ≠ 0 by decide)).trans (B.power i (by omega))
theorem twice (i : ℕ) : 2 * B.w i ≤ B.w (i+1) :=
  (mul_le_mul_of_nonneg_right (B.lo i) (B.pos i).le).trans
    ((sq _).symm.le.trans (B.power i (by omega)))
theorem product (i : ℕ) : 2 * B.w i * B.w i ≤ B.w (i+1) := by
  apply le_trans _ (B.power (k := 3) i (by omega))
  rw [pow_succ,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (B.lo i)
    (B.pos i).le) (B.pos i).le
theorem summation (i : ℕ) : (m:ℝ)*B.w i ≤ B.w (i+1) :=
  (mul_le_mul_of_nonneg_right (B.dim i) (B.pos i).le).trans
    ((sq _).symm.le.trans (B.power i (by omega)))
theorem finbound (i : ℕ) : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤ B.w i ^ m := by
  rw [Fintype.card_perm,Fintype.card_fin]
  apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg m) (B.dim i) m)
  exact_mod_cast Nat.factorial_le_pow m

def raw (m h k : ℕ) := (2:ℝ) ^ ((8*(m+h+1))^(k+1))

def model (m h : ℕ) : Scale m where
  w := raw m h
  lo i := le_self_pow₀ (by norm_num) (by positivity)
  dim i := by
    apply le_trans (b := (2:ℝ)^m) (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le)
    exact pow_le_pow_right₀ (by norm_num) ((show m ≤ 8*(m+h+1) by omega).trans
      (le_self_pow₀ (by omega) (by omega)))
  up i := by
    unfold raw
    rw [← pow_mul,pow_succ (8*(m+h+1)) (i+1)]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

end Scale

namespace Track
variable {m i j : ℕ} {B : Scale m} {ε x y z w : ℝ}
theorem bump (h : Track ε (B.w i) x y) (he : 0 ≤ ε) (hij : i ≤ j) :
    Track ε (B.w j) x y := h.mono he (B.mono hij)
theorem join (h : Track ε (B.w i) x y) (k : Track ε (B.w i) z w) (he : 0 ≤ ε) :
    Track ε (B.w (i+1)) (x+z) (y+w) :=
  (h.add k).mono he (by simpa [two_mul] using B.twice i)
theorem diff (h : Track ε (B.w i) x y) (k : Track ε (B.w i) z w) (he : 0 ≤ ε) :
    Track ε (B.w (i+1)) (x-z) (y-w) :=
  (h.sub k).mono he (by simpa [two_mul] using B.twice i)
theorem times (h : Track ε (B.w i) x y) (k : Track ε (B.w i) z w) (he : 0 ≤ ε) :
    Track ε (B.w (i+1)) (x*z) (y*w) := (h.mul k he).mono he (B.product i)
theorem aggregate {f g : Fin m → ℝ} (h : ∀ j, Track ε (B.w i) (f j) (g j))
    (he : 0 ≤ ε) : Track ε (B.w (i+1)) (∑ j, f j) (∑ j, g j) :=
  (sum h).mono he (by simpa using B.summation i)
end Track
end Graviterra.Absorption.Small

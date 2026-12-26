module
public import TetraStereo.RankCharacter

@[expose] public section
/-!
# Graviterra · Cyclic sums and kernel equations

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

All sums use the same positive Fourier sign. A block uses the sum of
clone indices, so the vector appears at the opposite frequency.
-/
noncomputable section
namespace Graviterra.Rank
open Finset
variable {p n : ℕ} [hp : Fact p.Prime]

theorem orthogonal (u : ZMod p) :
    (∑ x : ZMod p, chi (x * u)) = if u = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h,chi_zero,ZMod.card]
  have hu : chi u ≠ 1 := fun e => h (chi_inj (e.trans chi_zero.symm))
  have hs : (∑ x : ZMod p, chi (x * u)) * chi u = ∑ x : ZMod p, chi (x * u) := by
    rw [sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun x => ?_
    change _ = chi ((x+1)*u)
    rw [add_mul,one_mul,chi_add]
  exact (mul_eq_zero.mp (show (∑ x : ZMod p, chi (x * u)) * (chi u - 1) = 0 by
    rw [mul_sub,mul_one,hs,sub_self])).resolve_right (sub_ne_zero.mpr hu)

theorem inverse (f : ZMod p → ℝ) (j : ZMod p) :
    (∑ x, mode x f * chi (x * -j)) = (f j : ℂ) * p := by
  simp only [mode,sum_mul,mul_assoc,← chi_add,← mul_add]
  rw [sum_comm]
  simp only [← mul_sum,orthogonal,← sub_eq_add_neg,sub_eq_zero]
  simp

theorem constant_of_vanishing (f : ZMod p → ℝ)
    (h : ∀ x : ZMod p, x ≠ 0 → mode x f = 0) (j : ZMod p) : f j = f 0 := by
  apply Complex.ofReal_injective
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  apply mul_right_cancel₀ hp'
  rw [← inverse,← inverse]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : x = 0
  · simp only [e,zero_mul]
  · simp [h x e]

theorem translate (x l s : ZMod p) (f : ZMod p → ℝ) (v : ℝ) :
    (∑ k, ((f (k+l+s) * v : ℝ) : ℂ) * chi (x*k)) =
      (mode x f * chi (-(x*s))) * ((v : ℂ) * chi (-x*l)) := by
  simp only [mode,sum_mul,Complex.ofReal_mul]
  refine Fintype.sum_equiv ((Equiv.addRight l).trans (Equiv.addRight s)) _ _ fun k => ?_
  change _ = (f (k+l+s) : ℂ) * chi (x*(k+l+s)) * chi (-(x*s)) * ((v : ℂ) * chi (-x*l))
  rw [show (f (k+l+s) : ℂ) * chi (x*(k+l+s)) * chi (-(x*s)) *
          ((v : ℂ) * chi (-x*l)) =
          ((f (k+l+s) : ℂ) * v) * (chi (x*(k+l+s)) * chi (-(x*s)) * chi (-x*l))
      by ac_rfl,
      ← chi_add,← chi_add,mul_add,add_neg_cancel_right,mul_add,neg_mul,add_neg_cancel_right]

theorem modes (W : Fin n → Fin n → ZMod p → ℝ) (s : Fin n → Fin n → ZMod p)
    (v : Fin n × ZMod p → ℝ)
    (hv : ∀ i k, ∑ j, ∑ l, W i j (k + l + s i j) * v (j,l) = 0)
    (x : ZMod p) (i : Fin n) :
    ∑ j, mode x (W i j) * chi (-(x*s i j)) * mode (-x) (fun l => v (j,l)) = 0 := by
  have he : ∑ k, ((∑ j, ∑ l, W i j (k+l+s i j) * v (j,l) : ℝ) : ℂ) * chi (x*k) = 0 := by
    simp [hv]
  simp only [Complex.ofReal_sum,sum_mul] at he
  rw [sum_comm] at he
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  rw [sum_comm (s := (univ : Finset (ZMod p))) (t := (univ : Finset (ZMod p)))]
  change mode x (W i j) * chi (-(x*s i j)) * (∑ l, (v (j,l) : ℂ) * chi (-x*l)) = _
  rw [mul_sum]
  exact sum_congr rfl fun l _ => (translate x l _ _ _).symm

end Graviterra.Rank

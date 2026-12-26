module
public import TetraStereo.SpectralTwoOutside

/-! # Graviterra. Necessity of both gap signs, fractional example, quadratic witness -/
@[expose] public section
namespace Graviterra.Isolation
open Finset
variable {d k : ℕ} {g : Gaps d k} {x : Word d} {B : ℤ}

theorem isolates.signs (h : isolates g x B) (hd : 0 < d) (hb : size x + 1 ≤ B)
    (j : Option (Fin d)) : (∃ a, g a j < 0) ∧ ∃ a, 0 < g a j := by
  let w (t : ℤ) (i : Option (Fin d)) := x i + if i=j then t else 0
  have he (t : ℤ) : size (w t) = size x+t := by simp only [size,w,sum_add_distrib];simp
  have hs (t : ℤ) (a) : score (g a) (w t) = score (g a) x + g a j*t := by
    simp only [score,w,mul_add,sum_add_distrib,mul_ite,mul_zero]
    simp
  let i : Fin d := ⟨0,hd⟩
  have hx : 1 < size x := by
    have hle := sum_le_sum_of_subset_of_nonneg (subset_univ ({none,some i} : Finset _))
      (f:=x) (fun j _ _ => (h.pos j).le)
    simp only [show (none : Option (Fin d)) ∉ ({some i} : Finset _) by simp,
      not_false_eq_true,sum_insert,sum_singleton] at hle
    unfold size
    linarith [show 1 ≤ x none by have := h.pos none;omega,
      show 1 ≤ x (some i) by have := h.pos (some i);omega]
  have neg (t : ℤ) (ht : t = 1 ∨ t = -1) : ∃ a, score (g a) (w t) ≤ 0 := by
    have hv : valid B (w t) := by
      refine ⟨fun b => ?_,by rw [he];omega,by rw [he];omega⟩
      have := h.pos b
      unfold w;split <;> omega
    have hn : ¬ray x (w t) := by
      intro hr
      cases j with
      | none =>
        have h' := hr i
        simp [w] at h'
        rcases ht with hh|hh <;> rw [hh] at h' <;> nlinarith [h.pos (some i)]
      | some j =>
        have h' := hr j
        simp [w] at h'
        rcases ht with hh|hh <;> rw [hh] at h' <;> nlinarith [h.pos none]
    have hn' := mt (h.test _ hv).mp hn
    unfold win at hn'
    push Not at hn'
    exact hn'
  obtain ⟨a,ha⟩ := neg 1 (Or.inl rfl)
  obtain ⟨b,hb⟩ := neg (-1) (Or.inr rfl)
  rw [hs] at ha hb
  exact ⟨⟨a,by linarith [h.center a]⟩,⟨b,by linarith [h.center b]⟩⟩

theorem isolates.favorable (h : isolates g x B) (a) : ∃ i, 0 < g a i := by
  by_contra! he
  have hh : score (g a) x ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (he j) (h.pos j).le
  linarith [h.center a]

/-- Three probes and three rivals. Each argument consumes the same finite-budget
isolation hypothesis, including the word (1,1,0) itself. -/
theorem quadratic_witness (n a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℤ) (hn : 1 ≤ n)
    (h₁ : b₁ < 0 ∧ 0 < a₁ ∧ a₁ < c₁)
    (h₂ : a₂ < 0 ∧ 0 < b₂ ∧ b₂ < c₂)
    (h₃ : c₃ < 0 ∧ 0 < a₃ ∧ a₃ < b₃)
    (hit : ∀ u v w : ℤ, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 < u+v+w → u+v+w ≤ 2*n+1 →
      ((0 < u*a₁ + v*a₂ + w*a₃ ∧ 0 < u*b₁ + v*b₂ + w*b₃ ∧
        0 < u*c₁ + v*c₂ + w*c₃) ↔ u = v ∧ w = 0)) :
    n*(n+1) ≤ -c₃ := by
  have hx := (hit 1 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)).mpr ⟨rfl,rfl⟩
  simp only [one_mul,zero_mul,add_zero] at hx
  have hp {x : ℤ} (h : 0 < x) : n ≤ n*x := le_mul_of_one_le_right (by omega) (by omega)
  have hbad : ¬ (0 < (n-1)*a₁+n*a₂+0*a₃ ∧ 0 < (n-1)*b₁+n*b₂+0*b₃ ∧
      0 < (n-1)*c₁+n*c₂+0*c₃) :=
    mt (hit (n-1) n 0 (by omega) (by omega) (by omega) (by omega) (by omega)).mp (by omega)
  have hbig : n ≤ c₁ := by
    by_contra! ht
    apply hbad
    exact ⟨by nlinarith [hp hx.1],by nlinarith [hp hx.2.1],by nlinarith [hp hx.2.2]⟩
  by_contra! ht
  have hh := (hit n n 1 (by omega) (by omega) (by omega) (by omega) (by omega)).mp
    ⟨by nlinarith [hp hx.1], by nlinarith [hp hx.2.1],
      by nlinarith [mul_le_mul_of_nonneg_left (show n+1 ≤ c₁+c₂ by omega) (by omega : 0 ≤ n)]⟩
  omega

theorem fractional_kernel (p a b c d : ℤ) (hp : 3 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hbgt : a+b+c+d < p*(p+1)) :
    (p*(-3*a+b+c+d)+c-d = 0 ∧ (p+1)*(a-6*b+2*c+3*d)+c-d = 0) ↔
      (a=b ∧ b=c ∧ c=d) := by
  constructor
  · rintro ⟨he,hf⟩
    let y := -3*a+b+c+d
    let z := a-6*b+2*c+3*d
    have hdiv : p*(p+1) ∣ c-d := by
      refine ⟨z-y,?_⟩
      unfold z y
      linear_combination (p+1)*he - p*hf
    have heq : c-d=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
    have hy := (mul_eq_zero.mp (show p*y=0 by unfold y; linarith)).resolve_left (by omega)
    have hz := (mul_eq_zero.mp (show (p+1)*z=0 by unfold z;linarith)).resolve_left (by omega)
    unfold y at hy
    unfold z at hz
    omega
  · rintro ⟨rfl,rfl,rfl⟩;constructor <;> ring

end Graviterra.Isolation

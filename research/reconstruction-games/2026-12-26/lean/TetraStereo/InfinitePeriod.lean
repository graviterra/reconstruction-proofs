module
public import TetraStereo.InfiniteSpectrum
public import Mathlib.Algebra.Polynomial.Roots
/-! # Graviterra · The least eventual quasi-polynomial period

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

open Polynomial
namespace Period
variable {q t : ℕ}

def actual (r q d M : ℕ) := formula r q M d

/-- Eventual quasi-polynomiality in M with period t, even allowing real coefficients. -/
def has (f : ℕ → ℕ) (t : ℕ) :=
  0 < t ∧ ∃ (P : ℕ → ℝ[X]) (N : ℕ), ∀ M, N ≤ M → (P (M%t)).eval (M:ℝ) = (f M:ℝ)

def err (r q M : ℕ) := q*(r*M ⌈/⌉ q)-r*M

theorem ceil_shift (hq : 0 < q) (n k : ℕ) :
    ((n + q*k) ⌈/⌉ q) = (n ⌈/⌉ q) + k := by
  rw [Nat.ceilDiv_eq_add_pred_div,Nat.ceilDiv_eq_add_pred_div,
    show n + q*k + q - 1 = (n+q-1)+q*k by omega,Nat.add_mul_div_left _ _ hq]

theorem identity (hq : 0 < q) (r M : ℕ) :
    q*(r*M ⌈/⌉ q) = r*M + err r q (M%q) := by
  have h := (ceilDiv_le_iff_le_mul (b:=r*(M%q)) hq).mp le_rfl
  have he : r*M = r*(M%q) + q*(r*(M/q)) := by
    calc
      _ = r * (M%q + q*(M/q)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  unfold err
  rw [he,ceil_shift hq,mul_add]
  omega

def constituent (r q d i : ℕ) : ℝ[X] :=
  (∑ j ∈ range (d+1), X^j) + X^d * ((C (r:ℝ) * X + C (err r q i:ℝ))*C ((q:ℝ)⁻¹))

theorem works (hq : 0 < q) (r d M : ℕ) :
    (constituent r q d (M%q)).eval (M:ℝ) = (actual r q d M:ℝ) := by
  have e : (q:ℝ)*(r*M ⌈/⌉ q:ℕ) = (r:ℝ)*M + err r q (M%q) := by
    exact_mod_cast identity hq r M
  simp only [constituent,eval_add,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,
    actual,formula,Nat.cast_add,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul]
  rw [←e,mul_comm (q:ℝ),mul_assoc _ (q:ℝ),mul_inv_cancel₀ (by positivity : (q:ℝ) ≠ 0),mul_one]

theorem minimal {r d : ℕ} (hq : 0 < q) (hc : Nat.Coprime q r)
    (h : has (actual r q d) t) : q ∣ t := by
  obtain ⟨ht,P,N,h⟩ := h
  have agree (M) (hM : N ≤ M) (htM : t ∣ M) (hqM : q ∣ M) :
      (P 0).eval (M:ℝ) = (constituent r q d 0).eval (M:ℝ) := by
    have e := h M hM
    have e' := works hq r d M
    rw [Nat.mod_eq_zero_of_dvd htM] at e
    rw [Nat.mod_eq_zero_of_dvd hqM] at e'
    exact e.trans e'.symm
  let n := fun i : ℕ => (i+N)*(q*t)
  have hn (i : ℕ) : N ≤ n i :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (by positivity))
  have eq : P 0 = constituent r q d 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have fi : Function.Injective (fun i => (n i:ℝ)) := by
      intro i j e
      have hh : n i = n j := by dsimp at e; exact_mod_cast e
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < q*t) hh)
    apply (Set.infinite_range_of_injective fi).mono
    rintro _ ⟨i,rfl⟩
    exact agree (n i) (hn i) (by unfold n; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _)
      (by unfold n; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
  let M := n 0+t
  have hm : 0 < M := by unfold M;omega
  have e := h M ((hn 0).trans (Nat.le_add_right ..))
  have htM : t ∣ M := dvd_add (dvd_mul_of_dvd_right (dvd_mul_left ..) _) dvd_rfl
  rw [Nat.mod_eq_zero_of_dvd htM,eq] at e
  have he : err r q 0 = 0 := by simp [err]
  simp only [constituent,eval_add,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,actual,formula,
    Nat.cast_add,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,he,Nat.cast_zero,add_zero,add_right_inj] at e
  have h₁ := mul_left_cancel₀ (by positivity : (M:ℝ)^d ≠ 0) e
  have h₂ : q ∣ r*M := by
    refine ⟨r*M ⌈/⌉ q,?_⟩
    rw [← div_eq_mul_inv,div_eq_iff (by positivity : (q:ℝ) ≠ 0),mul_comm _ (q:ℝ)] at h₁
    exact_mod_cast h₁
  have h₃ : q ∣ n 0 := dvd_mul_of_dvd_right (dvd_mul_right ..) _
  exact (Nat.dvd_add_right h₃).mp (hc.dvd_of_dvd_mul_left h₂)

theorem least {r d : ℕ} (hq : 0 < q) (hc : Nat.Coprime q r) :
    has (actual r q d) q ∧ ∀ t, has (actual r q d) t → q ∣ t :=
  ⟨⟨hq,constituent r q d,0,fun M _ => works hq r d M⟩,fun _ => minimal hq hc⟩

end Period
end Graviterra.Capped.Depth

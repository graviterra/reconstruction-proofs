module
public import TetraStereo.SpectralTwoPacking
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Graviterra. A signed positional isolator for two rivals and arbitrary support -/
@[expose] public section
namespace Graviterra.Isolation
open Finset

variable {d : ℕ} {B N : ℤ} {x w : Word d}

theorem radix (hN : 0 < N) (z : Fin d → ℤ) (hz : ∀ i, |z i| < N)
    (hs : (∑ i, N^i.val*z i) = 0) : ∀ i, z i = 0 := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ d ih =>
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,
      ←mul_sum] at hs
    have hdiv : N ∣ z 0 := ⟨-(∑ i : Fin d, N^i.val*z i.succ),by linarith⟩
    have h0 : z 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
      have := abs_lt.mp (hz 0)
      omega)
    rw [h0,zero_add] at hs
    have he := ih (fun i => z i.succ) (fun i => hz i.succ)
      ((mul_eq_zero.mp hs).resolve_left hN.ne')
    exact Fin.cases h0 he

def signed (s : Fin d → ℤ) := ∀ i, s i = 1 ∨ s i = -1

def coarse (x : Word d) (s : Fin d → ℤ) (N : ℤ) : Word d
  | none => -(∑ i, N^i.val * (s i*x (some i)))
  | some i => N^i.val * (s i*x none)

theorem coarse_eval (x w : Word d) (s : Fin d → ℤ) (N : ℤ) :
    score (coarse x s N) w = ∑ i, N^i.val * (s i*(w (some i)*x none - w none*x (some i))) := by
  rw [score,Fintype.sum_option,coarse,neg_mul,sum_mul,←sum_neg_distrib,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [coarse]; ring

theorem coord_le (h : valid B w) (i : Option (Fin d)) : w i ≤ B :=
  (single_le_sum (f:=w) (fun j _ => h.1 j) (mem_univ i)).trans h.2.2

theorem coarse_zero (hx : ∀ i, 0 < x i) (hw : valid B w) {s : Fin d → ℤ}
    (hs : signed s) (hN : size x*B < N) : score (coarse x s N) w = 0 ↔ ray x w := by
  rw [coarse_eval]
  have hb := hw.2.1.trans_le hw.2.2
  have hxp : 0 < size x := sum_pos (fun i _ => hx i) univ_nonempty
  have hNp : 0 < N := (mul_pos hxp hb).trans hN
  have hentry (i) : x i ≤ size x :=
    single_le_sum (f:=x) (fun j _ => (hx j).le) (mem_univ _)
  have hpair (i j) : w i * x j < N :=
    lt_of_le_of_lt (mul_le_mul (coord_le hw i) (hentry j) (hx _).le hb.le)
      (by rw [mul_comm]; exact hN)
  constructor
  · intro he
    have hsmall (i) : |s i*(w (some i)*x none - w none*x (some i))| < N := by
      have h1 := hpair (some i) none
      have h2 := hpair none (some i)
      have h3 := mul_nonneg (hw.1 (some i)) (hx none).le
      have h4 := mul_nonneg (hw.1 none) (hx (some i)).le
      rcases hs i with h|h <;> rw [h,abs_lt] <;> constructor <;> linarith
    intro i
    have hi := radix hNp _ hsmall he i
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (by rcases hs i with h|h <;> omega))
  · intro he
    exact sum_eq_zero fun i _ => by rw [he i,sub_self,mul_zero,mul_zero]

theorem coarse_signed {s : Fin d → ℤ} (hx : ∀ i, 0 < x i) (hs : signed s)
    (hN : 0 < N) (i : Fin d) :
    (s i = 1 ↔ 0 < coarse x s N (some i)) ∧ (s i = -1 ↔ coarse x s N (some i) < 0) := by
  have hp := hx none
  have hn : 0 < N^i.val * x none := by positivity
  rcases hs i with h|h <;> simp [coarse,h] <;> omega

theorem coarse_anchor {x : Word (d+1)} {s : Fin (d+1) → ℤ}
    (hx : ∀ i, 0 < x i) (hs : signed s) (hl : s (Fin.last d) = 1)
    (hN : size x < N) : coarse x s N none < 0 := by
  have hxp : 0 < size x := sum_pos (fun i _ => hx i) univ_nonempty
  have hNp : 1 ≤ N := by omega
  have hn : 0 < N := by omega
  have hp : 0 < N^d := by positivity
  have hu : (∑ i : Fin d, x (some i.castSucc)) < N := by
    unfold size at hN
    rw [Fintype.sum_option,Fin.sum_univ_castSucc] at hN
    linarith [hx none,hx (some (Fin.last d))]
  have hlim : (∑ i : Fin d, N^i.val*x (some i.castSucc)) < N^d := by
    cases d with
    | zero => simp
    | succ d =>
      have hle := sum_le_sum (s:=univ) (fun i : Fin (d+1) => fun _ =>
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hNp (show i.val ≤ d by omega))
          (hx (some i.castSucc)).le)
      rw [←mul_sum] at hle
      rw [pow_succ]
      exact hle.trans_lt (mul_lt_mul_of_pos_left hu (by positivity))
  rw [coarse,neg_lt_zero,Fin.sum_univ_castSucc,hl,one_mul,Fin.val_last]
  have hle : -(∑ i : Fin d, N^i.val*x (some i.castSucc)) ≤
      ∑ i : Fin d, N^i.castSucc.val * (s i.castSucc*x (some i.castSucc)) := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    have he := hx (some i.castSucc)
    have hv : 0 < N^i.val*x (some i.castSucc) := by positivity
    rcases hs i.castSucc with h|h <;> simp [h]; omega
  have hlp : 1 ≤ x (some (Fin.last d)) := by have := hx (some (Fin.last d)); omega
  nlinarith

theorem coarse_bound {x : Word (d+1)} {s : Fin (d+1) → ℤ}
    (hx : ∀ i, 0 < x i) (hs : signed s) (hN : 0 < N) (i) :
    |coarse x s N i| ≤ N^d * size x := by
  have hNp : 1 ≤ N := by omega
  have hn (i : Fin (d+1)) := pow_le_pow_right₀ hNp (show i.val ≤ d by omega)
  have hs' (i : Fin (d+1)) : |s i| = 1 := by rcases hs i with h|h <;> simp [h]
  cases i with
  | none =>
    rw [coarse,abs_neg]
    apply (abs_sum_le_sum_abs _ _).trans
    have hle : (∑ i, |N^i.val * (s i*x (some i))|) ≤ ∑ i : Fin (d+1), N^d*x (some i) := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_mul,hs',one_mul,abs_of_pos (hx _),abs_of_pos (by positivity : 0 < N^i.val)]
      exact mul_le_mul_of_nonneg_right (hn _) (hx _).le
    rw [←mul_sum] at hle
    unfold size
    rw [Fintype.sum_option]
    exact hle.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hx _).le) (by positivity))
  | some i =>
    rw [coarse, abs_mul,abs_mul,hs',one_mul,abs_of_pos (hx _),abs_of_pos (by positivity : 0 < N^i.val)]
    exact mul_le_mul (hn i) (single_le_sum (fun j _ => (hx j).le) (mem_univ _))
      (hx _).le (by positivity)

end Graviterra.Isolation

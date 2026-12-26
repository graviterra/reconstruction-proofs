module
public import TetraStereo.SpectralTwoCarry

/-! # Graviterra. Compression preserves any strict integer equilibrium with a completion -/
@[expose] public section
namespace Graviterra.Isolation
open Finset

variable {d k l : ℕ} {B b H W : ℤ} {x : Word d}
variable {g : Gaps d k} {z : Fin l → Word d} {μ : Option (Fin k) → ℤ}

structure Frame (x : Word d) (g : Gaps d k) (z : Fin l → Word d)
    (μ : Option (Fin k) → ℤ) (H W : ℤ) : Prop where
  xpos (i) : 0 < x i
  kpos : 0 < k
  hpos : 0 < H
  pos (a) : 0 < μ a
  cap (a) : μ a ≤ W
  upper (a i) : |g a i| ≤ H
  extra (j i) : |z j i| ≤ H
  balance (i) : μ none*g none i + (∑ j, μ (some j)*g (some j) i) = 0
  kernel (w) : ((∀ j, score (g (some j)) w = 0) ∧ (∀ j, score (z j) w = 0)) ↔ ray x w

def rowPack (b : ℤ) (g : Gaps d k) (z : Fin l → Word d) (a : Fin k) : Word d :=
  fun i => pack b (fun j => g (some j) i) (fun j => z j i) a

def weighted (b : ℤ) (g : Gaps d k) (z : Fin l → Word d)
    (μ : Option (Fin k) → ℤ) : Gaps d k
  | none => fun i => -(∑ j, μ (some j)*rowPack b g z j i)
  | some a => fun i => μ none*rowPack b g z a i

theorem rowPack_eval (b : ℤ) (g : Gaps d k) (z : Fin l → Word d)
    (a : Fin k) (w : Word d) : score (rowPack b g z a) w =
      pack b (fun i => score (g (some i)) w) (fun j => score (z j) w) a := by
  simp only [score,rowPack,pack,prev,add_mul,sub_mul,sum_mul,ite_mul,zero_mul,mul_assoc,
    sum_add_distrib,sum_sub_distrib,mul_sum]
  congr 1
  · congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro a _; split <;> simp_all
  · rw [sum_comm]

theorem weighted_score (b : ℤ) (g : Gaps d k) (z : Fin l → Word d)
    (μ : Option (Fin k) → ℤ) (w : Word d) :
    score (weighted b g z μ none) w = -(∑ j, μ (some j)*score (rowPack b g z j) w) := by
  simp only [weighted,score,neg_mul,sum_mul,mul_assoc,sum_neg_distrib,mul_sum]
  rw [sum_comm]

theorem Frame.zero (h : Frame x g z μ H W) (hb : 0 < b) (hB : H*B < b^k)
    {w : Word d} (hw : valid B w) :
    (∀ a, 0 ≤ score (weighted b g z μ a) w) ↔ ray x w := by
  have hs (j : Fin l) : |score (z j) w| < b^k := by
    apply (abs_sum_le_sum_abs _ _).trans_lt
    have hle : (∑ i, |z j i*w i|) ≤ ∑ i, H*w i := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (hw.1 _)]
      exact mul_le_mul_of_nonneg_right (h.extra _ _) (hw.1 _)
    rw [←mul_sum] at hle
    exact hle.trans_lt ((mul_le_mul_of_nonneg_left hw.2.2 h.hpos.le).trans_lt hB)
  have he : (∀ j, score (rowPack b g z j) w = 0) ↔ ray x w := by
    simp only [rowPack_eval]
    exact (pack_zero _ _ h.kpos hb hs).trans (h.kernel w)
  have hp (j : Fin k) : score (weighted b g z μ (some j)) w =
      μ none*score (rowPack b g z j) w := by simp only [score,weighted,mul_sum,mul_assoc]
  rw [←he]
  constructor
  · intro hh
    have hn (j) : 0 ≤ score (rowPack b g z j) w := by
      have ht := hh (some j)
      rw [hp] at ht
      exact nonneg_of_mul_nonneg_right ht (h.pos _)
    have hnn (j) := mul_nonneg (h.pos (some j)).le (hn j)
    have hv := hh none
    rw [weighted_score,neg_nonneg] at hv
    have hzero := hv.antisymm (sum_nonneg (fun j _ => hnn j))
    exact fun j => (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun a _ => hnn a).mp hzero
      j (mem_univ _))).resolve_left (h.pos _).ne'
  · rintro hh (_|j)
    · simp [weighted_score,hh]
    · simp [hp,hh]

theorem pack_error (y : Fin k → ℤ) (u : Fin l → ℤ) (a : Fin k)
    (hH : 0 < H) (hy : ∀ j, |y j| ≤ H) (hu : ∀ j, |u j| ≤ H)
    (hb : 0 < b) (hl : 0 < l) :
    |pack b y u a - b^l*y a| ≤ ((k:ℤ)+l) * (b^(l-1)*H) := by
  have hb' : 1 ≤ b := by omega
  have hle : H ≤ b^(l-1)*H :=
    le_mul_of_one_le_left hH.le (one_le_pow₀ hb')
  have h1 : |prev y a| ≤ (k:ℤ)*(b^(l-1)*H) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hh (j : Fin k) : |if j.val+1=a.val then y j else 0| ≤ b^(l-1)*H := by
      split
      · exact (hy j).trans hle
      · rw [abs_zero];omega
    simpa using sum_le_sum (s:=univ) (fun j _ => hh j)
  have h2 : |∑ j, coeff b a j * u j| ≤ (l:ℤ)*(b^(l-1)*H) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hh (j : Fin l) : |coeff b a j * u j| ≤ b^(l-1)*H := by
      rw [abs_mul]
      unfold coeff
      split
      · rw [abs_of_pos (by positivity : 0 < b^(k*j.val%l))]
        exact mul_le_mul (pow_le_pow_right₀ hb' (show k*j.val%l ≤ l-1 by
          have := Nat.mod_lt (k*j.val) hl; omega)) (hu _) (abs_nonneg _) (by positivity)
      · simp only [abs_zero,zero_mul];omega
    simpa using sum_le_sum (s:=univ) (fun j _ => hh j)
  rw [pack,abs_le]
  constructor <;> linarith [abs_le.mp h1,abs_le.mp h2]

def err (k l : ℕ) (H W : ℤ) := ((k:ℤ)+1)*W*((k:ℤ)+l)*H

theorem Frame.error (h : Frame x g z μ H W) (hb : 0 < b) (hl : 0 < l) (a i) :
    |weighted b g z μ a i - (b^l*μ none)*g a i| ≤ err k l H W * b^(l-1) := by
  let M := ((k:ℤ)+l)*(b^(l-1)*H)
  have hw := (h.pos none).trans_le (h.cap none)
  have hH := h.hpos
  have hm : 0 ≤ M := by unfold M;positivity
  have hu (a : Option (Fin k)) (j : Fin k) :
      |μ a*(rowPack b g z j i - b^l*g (some j) i)| ≤ W*M := by
    rw [abs_mul,abs_of_pos (h.pos _)]
    exact mul_le_mul (h.cap a) (pack_error _ _ _ hH (fun j => h.upper (some j) i)
      (fun j => h.extra j i) hb hl) (abs_nonneg _) hw.le
  have he : err k l H W * b^(l-1) = (k:ℤ)*(W*M) + W*M := by unfold err M; ring
  rw [he]
  cases a with
  | some j =>
    rw [weighted,show μ none * rowPack b g z j i - b^l * μ none * g (some j) i =
      μ none*(rowPack b g z j i - b^l*g (some j) i) by ring]
    exact (hu _ _).trans (le_add_of_nonneg_left (by positivity))
  | none =>
    have hs : weighted b g z μ none i - b^l*μ none*g none i =
        -(∑ j, μ (some j)*(rowPack b g z j i - b^l*g (some j) i)) := by
      simp only [weighted,mul_sub,sum_sub_distrib,mul_left_comm (μ _) (b^l),←mul_sum]
      linear_combination -(b^l)*h.balance i
    rw [hs,abs_neg]
    apply (abs_sum_le_sum_abs _ _).trans
    have hh := sum_le_sum (s:=univ) (fun j _ => hu (some j) j)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))

end Graviterra.Isolation

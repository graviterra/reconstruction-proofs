module
public import TetraStereo.InfiniteMass
/-! # Graviterra · Exact normalized asymptotics for the extremizing menus

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth.Mixed
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {d m n : ℕ} {S : Finset I} {h : I → ℕ} {v : J → ℕ}

variable [Fintype I] [Fintype J] {r : ℝ} {x : J → ℕ} {y : J → ℝ}

namespace Rate

def To (x : ℕ → ℕ) (d : ℕ) (c : ℝ) :=
  Tendsto (fun n => (x n:ℝ)/(n:ℝ)^d) atTop (𝓝 c)

variable {u w : ℕ → ℕ} {a b : ℝ}

theorem add (h : To u d a) (k : To w d b) : To (fun n => u n + w n) d (a+b) := by
  unfold To at *
  simpa only [Nat.cast_add,add_div] using h.add k

theorem scale (h : To u d a) (m : ℕ) : To (fun n => m*u n) d (m*a) := by
  unfold To at *
  simpa only [Nat.cast_mul,mul_div_assoc] using h.const_mul (m:ℝ)

theorem shift (h : To u d a) : To u (d+1) 0 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  unfold To at *
  simpa only [mul_zero,pow_succ,←div_eq_mul_inv,div_div] using h.mul ht

theorem fixed (c : ℕ) (hd : 0 < d) : To (fun _ => c) d 0 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [To,inv_pow,←div_eq_mul_inv,zero_pow hd.ne',mul_zero] using
    (ht.pow d).const_mul (c:ℝ)

theorem times (h : To u d a) : To (fun n => n*u n) (d+1) a := by
  unfold To at *
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.cast_mul,pow_succ']
  field_simp

theorem lin : To (fun n => n) 1 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [pow_one,div_self (by positivity)]

theorem ceil (h : To u d a) (hd : 0 < d) (hm : 0 < m) :
    To (fun n => u n ⌈/⌉ m) d (a/m) := by
  have H := add h (fixed m hd)
  unfold To at *
  rw [add_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.div_const (m:ℝ)) (H.div_const (m:ℝ))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)),div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast (show u n ≤ (u n ⌈/⌉ m)*m by
      rw [Nat.mul_comm];exact (ceilDiv_le_iff_le_mul hm).mp le_rfl)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)),div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast (show (u n ⌈/⌉ m)*m ≤ u n+m by
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact (Nat.div_mul_le_self _ _).trans (by omega))

theorem upper (p : List ℕ) (hn : p ≠ []) : To (fun n => cap n p) (p.length-1) p.prod := by
  induction p with
  | nil => contradiction
  | cons m p ih =>
    cases p with
    | nil =>
      simp [To,cap]
    | cons t p =>
      let q := t::p
      have h := ih (List.cons_ne_nil _ _)
      have e := add (shift h) (scale (add (fixed 1 (Nat.succ_pos (q.length-1))) (times h)) m)
      simpa only [q,cap,List.prod_cons,List.length_cons,Nat.add_sub_cancel,Nat.cast_mul,
        zero_add] using e

theorem coeff {r q : ℕ} (hq : 0 < q) (d) :
    To (fun n => formula r q (n+1) d) (d+1) (r/q:ℝ) := by
  induction d with
  | zero =>
    have h := add (fixed 1 zero_lt_one)
      (ceil (scale (add lin (fixed 1 zero_lt_one)) r) zero_lt_one hq)
    simpa [formula] using h
  | succ d ih =>
    have h := add (fixed 1 (Nat.succ_pos (d+1))) (add (times ih) (shift ih))
    simpa only [recurrence,add_mul,one_mul,zero_add,add_zero] using h

end Rate
end Graviterra.Capped.Depth.Mixed

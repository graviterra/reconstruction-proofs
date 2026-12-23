module
public import TetraStereo.Random
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
/-!
# Graviterra · Controlling the loss of binomial layers
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The estimates need neither a normal approximation nor an asymptotic
condition on the budget. A short window of comparable layers suffices
even just below the middle layer.
-/

noncomputable section
namespace Graviterra.Uniform
namespace Layers
open Finset
variable {d n N L t : ℕ} {c : ℝ}

lemma whole (d n : ℕ) : B d n = ∑ i ∈ range (n+1), d.choose i := by
  unfold B
  apply sum_subset (range_mono (by omega))
  intro i hi low
  rw [mem_range] at hi low
  exact Nat.choose_eq_zero_of_lt (by omega)

lemma tail (d n : ℕ) : B d n = P d n + 1 := by
  unfold B P
  rw [sum_range_succ',min_comm]
  simp

lemma mono (d : ℕ) (le : n ≤ N) : B d n ≤ B d N := by
  rw [whole,whole]
  exact sum_le_sum_of_subset (range_mono (by omega))

lemma step (d n : ℕ) : B d (n+1) = B d n + d.choose (n+1) := by
  rw [whole,whole,sum_range_succ]

lemma at_least (d : ℕ) (p : 0 < n) : d+1 ≤ B d n := by
  apply le_trans _ (mono d (show 1 ≤ n from p))
  rw [step]
  simp [whole,add_comm]

lemma twice (d N : ℕ) : B (d+1) N ≤ 2 * B d N := by
  cases N with
  | zero => simp [whole]
  | succ N =>
    have h : B d N ≤ B d (N+1) := mono d (Nat.le_succ N)
    have eq : B (d+1) (N+1) = B d N + B d (N+1) := by
      rw [whole,whole,whole,sum_range_succ' _ (N+1),sum_range_succ' (fun i => d.choose i) (N+1)]
      simp only [Nat.choose_succ_succ',sum_add_distrib,Nat.choose_zero_right,add_assoc]
    omega

lemma shrink (b r N : ℕ) : B (b+r) N ≤ 2^r * B b N := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    exact (twice _ _).trans (Nat.mul_le_mul_left 2 ih)

lemma recurrence (d i : ℕ) :
    (d.choose (i+1) : ℝ) * ((i:ℝ)+1) = (d.choose i : ℝ) * ((d-i:ℕ):ℝ) := by
  exact_mod_cast Nat.choose_succ_right_eq d i

lemma ratio (hn : n < d) (hc : 0 ≤ c)
    (bound : (n:ℝ)+1 ≤ c*((d:ℝ)-n)) :
    (B d n : ℝ) ≤ c * B d (n+1) := by
  have each (i : ℕ) (hi : i ≤ n) : (d.choose i : ℝ) ≤ c * d.choose (i+1) := by
    have small : i ≤ d := by omega
    have h : (i:ℝ)+1 ≤ c*((d-i : ℕ):ℝ) := by
      rw [Nat.cast_sub small]
      have e : (i:ℝ) ≤ n := Nat.cast_le.mpr hi
      exact (add_le_add_left e _).trans (bound.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left e _) hc))
    apply le_of_mul_le_mul_right _ (show 0 < ((d-i:ℕ):ℝ) by exact_mod_cast Nat.sub_pos_of_lt (by omega : i < d))
    rw [← recurrence]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)
  rw [whole,whole,sum_range_succ' _ (n+1)]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Nat.cast_nonneg (d.choose 0))) hc)
  rw [mul_sum]
  exact sum_le_sum (fun i hi => each i (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma low (hn : n ≤ d) (hc : 0 ≤ c)
    (bound : (n:ℝ) ≤ c*((d:ℝ)-n+1)) (hL : L ≤ n) :
    (B d (n-L) : ℝ) ≤ c^L * B d n := by
  induction L with
  | zero => simp
  | succ L ih =>
    let m := n-(L+1)
    have e : m+1 = n-L := by unfold m; omega
    have hm : m < d := by unfold m; omega
    have le : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
    have h := ratio hm hc (le.trans (bound.trans (mul_le_mul_of_nonneg_left (by linarith) hc)))
    rw [e] at h
    rw [pow_succ',mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (ih (by omega)) hc)

lemma prior (hn : n ≤ d) (hc : 0 ≤ c)
    (bound : c*((d:ℝ)-n+t+1) ≤ (n:ℝ)-t) (hj : L ≤ t) (ht : t ≤ n) :
    c^L * (d.choose n : ℝ) ≤ (d.choose (n-L) : ℝ) := by
  induction L with
  | zero => simp
  | succ j ih =>
    let i := n-(j+1)
    have e : i+1=n-j := by unfold i; omega
    have hi : i < d := by omega
    have le : (n:ℝ) ≤ i+t := by exact_mod_cast (show n ≤ i+t by omega)
    have h : c*((d-i : ℕ):ℝ) ≤ (i:ℝ)+1 := by
      rw [Nat.cast_sub hi.le]
      exact (mul_le_mul_of_nonneg_left (by linarith : (d:ℝ)-i ≤ d-n+t+1) hc).trans
        (bound.trans (by linarith))
    have nextle : c * (d.choose (i+1) : ℝ) ≤ (d.choose i : ℝ) := by
      apply le_of_mul_le_mul_right _ (show 0 < ((d-i:ℕ):ℝ) by exact_mod_cast Nat.sub_pos_of_lt hi)
      rw [← recurrence]
      exact (show c * (d.choose (i+1) : ℝ) * ↑(d-i:ℕ) =
          (d.choose (i+1) : ℝ) * (c * ↑(d-i:ℕ)) by ring).trans_le
        (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    rw [e] at nextle
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hc).trans nextle

lemma window (hn : n ≤ d) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (bound : c*((d:ℝ)-n+t+1) ≤ (n:ℝ)-t) (ht : t ≤ n)
    (loss : 2*(t:ℝ)*(1-c) ≤ 1) :
    (t:ℝ) * d.choose n ≤ 2 * B d n := by
  have near (i) (le : i ≤ t) : (d.choose n : ℝ) ≤ 2 * d.choose (n-i) := by
    have h := one_add_mul_le_pow (show -2 ≤ c - 1 by linarith) i
    rw [show 1+(c-1)=c by ring] at h
    have small : (i:ℝ)*(1-c) ≤ t*(1-c) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by linarith)
    have ge : 1 ≤ 2*c^i := by linarith
    have rel := mul_le_mul_of_nonneg_right ge (Nat.cast_nonneg (α := ℝ) (d.choose n))
    have po := prior hn hc bound le ht
    linarith
  have total (i) (le : i ≤ t) :
      (i:ℝ) * d.choose n ≤ 2 * ((B d n : ℝ) - B d (n-i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have old := ih (by omega)
      have curr := near i (by omega)
      have sz : B d (n-i) = B d (n-(i+1)) + d.choose (n-i) := by
        simpa only [show n-(i+1)+1 = n-i by omega] using step d (n-(i+1))
      have cast : (B d (n-i) : ℝ) = B d (n-(i+1)) + (d.choose (n-i) : ℝ) := by
        exact_mod_cast sz
      push_cast
      linarith
  linarith [total t le_rfl,Nat.cast_nonneg (α := ℝ) (B d (n-t))]

lemma high (hn : n ≤ d) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (bound : c*((d:ℝ)-n+L+t+1) ≤ (n:ℝ)-L-t) (ht : t+L ≤ n)
    (loss : 2*(t:ℝ)*(1-c) ≤ 1) :
    (t:ℝ) * ((B d n : ℝ) - B d (n-L)) ≤ 2 * L * (B d n : ℝ) := by
  induction L with
  | zero => simp
  | succ i ih =>
    push_cast at bound ⊢
    have old := ih (by linarith) (by omega)
    have im : i ≤ n := by omega
    have near := window (show n-i ≤ d by omega) hc hc'
      (by rw [Nat.cast_sub im]; linarith) (show t ≤ n-i by omega) loss
    have le : (B d (n-i) : ℝ) ≤ B d n := Nat.cast_le.mpr (mono d (Nat.sub_le _ _))
    have sz : B d (n-i) = B d (n-(i+1)) + d.choose (n-i) := by
      simpa only [show n-(i+1)+1 = n-i by omega] using step d (n-(i+1))
    have cast : (B d (n-i) : ℝ) = B d (n-(i+1)) + (d.choose (n-i) : ℝ) := by
      exact_mod_cast sz
    rw [cast] at old
    linarith


lemma cube_fraction (u : ℕ) (hd : 2 ≤ d) (h : 2*u+1 ≤ min d N)
    (m : ℕ) (hm : m ≤ N-2*u) :
    (1 - 1 / (2:ℝ)^(u+1)) * B d m ≤ (J d N : ℝ) + 2^u := by
  let b := d-(2*u+1)
  let k := N-2*u
  have rate : 1 ≤ (2:ℝ)^(u+1) := one_le_pow₀ (by norm_num)
  have s : B d m ≤ 2^(2*u+1) * B b k := by
    have h1 := shrink b (2*u+1) k
    rw [show b+(2*u+1) = d by unfold b; omega] at h1
    exact (mono d hm).trans h1
  have sc : (B d m : ℝ) ≤ 2^(2*u+1) * (B b k : ℝ) := by exact_mod_cast s
  have raw := cube d N (u+1) hd (by omega) (by omega)
  rw [show 2*(u+1)-1 = 2*u+1 by omega,show 2*(u+1)-2 = 2*u by omega,
    Nat.add_sub_cancel] at raw
  have nat : (2^(u+1)-1)*2^u*B b k ≤ J d N + 2^u := by unfold b k; omega
  have real : ((2:ℝ)^(u+1)-1)*2^u*B b k ≤ (J d N : ℝ) + 2^u := by
    have hn : 1 ≤ (2:ℕ)^(u+1) := one_le_pow₀ (by decide)
    have e := Nat.cast_le (α := ℝ) |>.mpr nat
    push_cast [Nat.cast_sub hn] at e
    exact e
  have pos : 0 ≤ 1 - 1 / (2:ℝ)^(u+1) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr rate)
  refine (mul_le_mul_of_nonneg_left sc pos).trans ?_
  apply le_trans _ real
  rw [show 2*u+1=u+1+u by omega,pow_add]
  exact le_of_eq (by field_simp; ring)

lemma sparse (hd : n < d) (pos : 0 < n) (hc : 0 ≤ c)
    (small : (n:ℝ) ≤ c*((d:ℝ)-n+1)) :
    (1-c) * B d n ≤ (J d n : ℝ) := by
  have tail := low hd.le hc small (show 1 ≤ n from pos)
  rw [pow_one] at tail
  have sz : B d n = B d (n-1) + d.choose n := by
    simpa only [Nat.sub_add_cancel pos] using step d (n-1)
  have eq : (B d n : ℝ) = B d (n-1) + (d.choose n : ℝ) := by exact_mod_cast sz
  have e : (d.choose n : ℝ) ≤ J d n := Nat.cast_le.mpr (top d n pos hd)
  linarith

lemma middle (hd : n < d) (hc : 0 ≤ c)
    (small : (n:ℝ) ≤ c*((d:ℝ)-n+1)) (wide : 2*L < n)
    {C : ℕ} (enough : L+C ≤ n) {δ : ℝ}
    (tiny : c^L ≤ δ) (slack : 1/(2:ℝ)^C ≤ δ)
    (error : (B d L : ℝ) * Real.exp (-(((n-L:ℕ):ℝ) / 2^(L+C))) ≤ δ) :
    (1-3*δ) * B d n ≤ (J d n : ℝ) := by
  have ratio := low hd.le hc small (show L ≤ n by omega)
  have decay := ratio.trans (mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg _))
  have le : (B d (n-L) : ℝ) ≤ B d n := Nat.cast_le.mpr (mono d (Nat.sub_le _ _))
  have pp := le_trans (by positivity : 0 ≤ 1/(2:ℝ)^C) slack
  have warm := mul_le_mul_of_nonneg_right (add_le_add slack error) (sub_nonneg.mpr le)
  have aux := mul_nonneg pp (Nat.cast_nonneg (α := ℝ) (B d (n-L)))
  linarith [random_band d n L C wide enough hd]

lemma near (u : ℕ) (hd : 2 ≤ d) (hn : n ≤ d) (nN : n ≤ N)
    (same : B d n = B d N) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (bound : c*((d:ℝ)-n+↑(2*u:ℕ)+t+1) ≤ (n:ℝ)-↑(2*u:ℕ)-t)
    (ht : t+2*u ≤ n) (loss : 2*(t:ℝ)*(1-c) ≤ 1)
    (tp : 0 < t) {δ : ℝ} (decay : 1/(2:ℝ)^(u+1) ≤ δ)
    (enough : 2 * ((2*u:ℕ):ℝ) ≤ δ*t) (leftover : (2:ℝ)^u ≤ δ*d) :
    (1-3*δ) * B d N ≤ (J d N : ℝ) := by
  have best := cube_fraction (N := N) u hd (by omega) (n-2*u) (by omega)
  have layers := high (L := 2*u) hn hc hc' bound ht loss
  have sm : (B d n : ℝ) - B d (n-2*u) ≤ δ * B d n := by
    apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ) by positivity)
    exact layers.trans ((mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg _)).trans_eq (by ring))
  have mono' : (B d (n-2*u) : ℝ) ≤ B d n := Nat.cast_le.mpr (mono d (Nat.sub_le _ _))
  have dp := le_trans (by positivity : 0 ≤ 1/(2:ℝ)^(u+1)) decay
  have aux := mul_le_mul decay mono' (Nat.cast_nonneg _) dp
  have le : (d:ℝ) ≤ B d n := Nat.cast_le.mpr (by have := at_least d (show 0 < n by omega); omega)
  have cost := leftover.trans (mul_le_mul_of_nonneg_left le dp)
  rw [← same]
  linarith only [sm,best,aux,cost]

end Layers
end Graviterra.Uniform

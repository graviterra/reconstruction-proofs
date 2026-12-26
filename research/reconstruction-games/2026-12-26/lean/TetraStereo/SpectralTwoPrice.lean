module
public import TetraStereo.SpectralTwoRadix

/-! # Graviterra. Strict composite rankings and the sharp two-rival exponent -/
@[expose] public section
namespace Graviterra.Isolation
open Finset

variable {d k : ℕ} {B N q : ℤ} {x w : Word d}

def strict (g : Gaps d k) (w : Word d) :=
  (∀ a, score (g a) w ≠ 0) ∧ Function.Injective fun a => score (g a) w

def adjust (g : Gaps d k) (p : Option (Fin k) → ℤ) (B q : ℤ) : Gaps d k :=
  fun a i => (q*B+1)*g a i + p a

theorem adjust_eval (g : Gaps d k) (p : Option (Fin k) → ℤ) (B q : ℤ) (w : Word d) (a) :
    score (adjust g p B q a) w = (q*B+1)*score (g a) w + p a*size w := by
  simp only [score,size,adjust,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem priority_sign {u p S M : ℤ} (hp : 0 < p*S) (hm : p*S ≤ M) :
    (0 < (M+1)*u+p*S ↔ 0 ≤ u) ∧ ((M+1)*u+p*S < 0 ↔ u < 0) := by
  by_cases hu : 0 ≤ u
  · have hh := mul_nonneg (show 0 ≤ M+1 by omega) hu
    omega
  have hh := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) (show 0 ≤ M+1 by omega)
  rw [mul_neg_one] at hh; omega

theorem priority {g : Gaps d k} {p : Option (Fin k) → ℤ}
    (hp : ∀ a, 0 < p a ∧ p a ≤ q) (hi : Function.Injective p) (hw : valid B w) :
    strict (adjust g p B q) w ∧ (win (adjust g p B q) w ↔ ∀ a, 0 ≤ score (g a) w) := by
  have hn (a) := mul_pos (hp a).1 hw.2.1
  have hu (a) := mul_le_mul (hp a).2 hw.2.2 hw.2.1.le ((hp a).1.le.trans (hp a).2)
  have hh (a) := priority_sign (u:=score (g a) w) (hn a) (hu a)
  have hlt (a b) (hab : score (g a) w < score (g b) w) :
      score (adjust g p B q a) w < score (adjust g p B q b) w := by
    rw [adjust_eval,adjust_eval]
    have ht := hn b
    have hb := hu b
    have hm : 0 ≤ q*B+1 := by omega
    nlinarith [hu a, mul_le_mul_of_nonneg_left (show score (g a) w+1 ≤ score (g b) w by omega) hm]
  refine ⟨⟨fun a => ?_,fun a b he => ?_⟩,forall_congr' fun a => ?_⟩
  · rw [adjust_eval]
    have := hh a
    omega
  · change score (adjust g p B q a) w = score (adjust g p B q b) w at he
    rcases lt_trichotomy (score (g a) w) (score (g b) w) with ht|ht|ht
    · exact False.elim ((hlt a b ht).ne he)
    · rw [adjust_eval,adjust_eval,ht,add_right_inj] at he
      exact hi (mul_right_cancel₀ hw.2.1.ne' he)
    · exact False.elim ((hlt b a ht).ne he.symm)
  · rw [adjust_eval]; exact (hh a).1

def pair (c : Word d) : Gaps d 1
  | none => c
  | some _ => fun i => -c i
def prio : Option (Fin 1) → ℤ
  | none => 1
  | some _ => 2

theorem pair_priority (c : Word d) (hw : valid B w) :
    strict (adjust (pair c) prio B 2) w ∧
      (win (adjust (pair c) prio B 2) w ↔ score c w = 0) := by
  have hp : ∀ a, 0 < prio a ∧ prio a ≤ 2 := by intro a; cases a <;> simp [prio]
  have hi : Function.Injective prio := by
    rintro (_|a) (_|b) he <;> simp [prio] at he ⊢
    exact Subsingleton.elim _ _
  obtain ⟨hs,he⟩ := priority (g:=pair c) hp hi hw
  refine ⟨hs,he.trans ?_⟩
  have neg (a : Fin 1) : score (pair c (some a)) w = -score c w := by
    simp [score,pair]
  constructor
  · intro h
    have he : 0 ≤ score c w := h none
    have hn := h (some 0)
    rw [neg] at hn
    omega
  · rintro he (_|a)
    · change 0 ≤ score c w; rw [he]
    · rw [neg,he];simp

def order2 (g : Gaps d 1) (i : Option (Fin d)) (s : ℤ) :=
  (0 < g none i ↔ s=1) ∧ (g none i < 0 ↔ s = -1) ∧
  (0 < g (some 0) i ↔ s = -1) ∧ (g (some 0) i < 0 ↔ s=1)

theorem pair_order (c : Word d) {s : ℤ} (i : Option (Fin d)) (hb : 0 < B)
    (hs : s=1 ∨ s= -1) (hp : s=1 ↔ 0 < c i) (hn : s = -1 ↔ c i < 0) :
    order2 (adjust (pair c) prio B 2) i s := by
  have h1 := priority_sign (u:=c i) (p:=1) (S:=1) (M:=2*B) (by omega) (by omega)
  have h2 := priority_sign (u:=-c i) (p:=2) (S:=1) (M:=2*B) (by omega) (by omega)
  simp only [order2,adjust,pair,prio,mul_neg]
  simp only [mul_one,mul_neg] at h1 h2
  omega

theorem realize_pair {x : Word (d+1)} {s : Fin (d+1) → ℤ}
    (hx : ∀ i, 0 < x i) (hs : signed s) (hl : s (Fin.last d) = 1) (hb : size x ≤ B) :
    ∃ g : Gaps (d+1) 1, isolates g x B ∧
      (∀ w, valid B w → strict g w) ∧ order2 g none (-1) ∧
      (∀ i, order2 g (some i) (s i)) ∧
      ∀ a i, |g a i| ≤ (2*B+1)*((size x*B+1)^d*size x)+2 := by
  have hxp : 0 < size x := sum_pos (fun i _ => hx i) univ_nonempty
  have hbp := hxp.trans_le hb
  let N := size x*B+1
  have hN : size x < N := by unfold N; nlinarith [show 1 ≤ B by omega]
  have hn := hxp.trans hN
  let c := coarse x s N
  have hc : c none < 0 := coarse_anchor hx hs hl hN
  refine ⟨adjust (pair c) prio B 2,⟨hx,hb,fun w hw => ?_⟩,fun w hw => (pair_priority c hw).1,
    pair_order c none hbp (by omega) (by omega) (by omega),fun i => ?_,fun a i => ?_⟩
  · exact (pair_priority c hw).2.trans (coarse_zero hx hw hs (by unfold N; omega))
  · obtain ⟨h1,h2⟩ := coarse_signed hx hs hn i
    exact pair_order c _ hbp (hs i) h1 h2
  · have hu : |c i| ≤ N^d*size x := coarse_bound hx hs hn i
    have hle := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*B+1 by omega)
    have hh : |(2*B+1)*c i| ≤ (2*B+1)*(N^d*size x) := by
      rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ 2*B+1)]
      exact hle
    change |adjust (pair c) prio B 2 a i| ≤ (2*B+1)*(N^d*size x)+2
    cases a <;> simp only [adjust,pair,prio,mul_neg] <;> rw [abs_le] <;>
      have := abs_le.mp hh <;> omega

end Graviterra.Isolation

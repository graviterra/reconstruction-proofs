module
public import TetraStereo.FramingAdjoin
/-! # Graviterra · The exact cost of one last rival and one outside letter

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {x : Word d} {g : Gaps d k} {u : Idx k → ℤ}

theorem increase (he : EqTest g x) (hx : ∀ i, 0 < x i) (hk : 0 < k) (hkd : k ≤ d)
    (hu : ∀ a, 0 < u a) :
    ∃ K L : ℤ, 0 < K ∧ 0 < L ∧ ∀ B, size x ≤ B →
      ∃ (f : Gaps d k) (t : Idx k → ℤ) (c : Word d) (z : ℤ),
      respects g f ∧ (∀ a i, f a i < c i) ∧ (∀ i, 0 < c i) ∧
      z < 0 ∧ (∀ a, 0 < t a) ∧ (∀ a b, u a < u b → t a < t b) ∧
      augmented f t c x z B ∧ distinct f t c z B ∧
      (∀ a i, |f a i|^k ≤ K*B^d) ∧ (∀ i, |c i|^k ≤ K*B^d) ∧
      (∀ a, |t a| ≤ L*B) ∧ |z|^k ≤ K*B^(d+k) := by
  obtain ⟨μ,C,_,hC,h⟩ := coarse he hx hk hkd
  obtain ⟨p,q,hi,hq,hp⟩ := assign (A:=Option (Idx k))
  obtain ⟨U,hU⟩ := (Set.finite_range (fun a => |u a|)).bddAbove
  have hU' : 0 < U := (abs_pos.mpr (hu none).ne').trans_le (hU ⟨none,rfl⟩)
  let D := (2*q+1)*3
  have hD : 0 < D := by unfold D;positivity
  refine ⟨D^k*C,(2*q+1)*U,by positivity,by positivity,fun B hB => ?_⟩
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => hx i) univ_nonempty) hB
  obtain ⟨f,M,hf,_,hz,hm,hM,ha⟩ := h B hB
  have ht := adjoin hp hi hm hb hz u
  have bound {v : ℤ} (hv : |v| ≤ 3*M) (a) : |(q*B+1)*v + p a|^k ≤ D^k*C*B^d := by
    apply power hb hM hkd hD
    exact (entry hp hb (by positivity) hv a).trans (le_of_eq (by unfold D;ring))
  refine ⟨_,_,_,_,hf.trans (respects_adjust _ (fun j => hp (some j)) hb),?_,?_,?_,?_,?_,
    ht.1,ht.2,fun a i => bound ((ha a i).trans (by omega)) _,fun i => bound (by rw [abs_le];omega) _,
    fun a => entry hp hb hU' (hU ⟨a,rfl⟩) _,?_⟩
  · intro a i
    exact rank_entry hp hb ((le_abs_self _).trans_lt ((ha a i).trans_lt (by omega))) _ _
  · intro i
    exact add_pos (by positivity) (hp none).1
  · have hs := priority_sign (u:= -((M+1)*B+1)) (mul_pos (hp none).1 zero_lt_one)
      (mul_le_mul (hp none).2 (show 1 ≤ B from hb) zero_le_one hq.le)
    simpa using hs.2.mpr (by nlinarith)
  · exact fun a => add_pos (mul_pos (by positivity) (hu a)) (hp _).1
  · exact fun _ _ e => rank_entry hp hb e _ _
  · have hu' : |-((M+1)*B+1)| ≤ 3*M*B := by
      rw [abs_neg,abs_of_pos (by positivity : 0 < (M+1)*B+1)]
      nlinarith [show 1 ≤ M from hm,show 1 ≤ B from hb]
    have h1 := entry hp hb (by positivity) hu' none
    have h2 := h1.trans (le_of_eq (show (2*q+1)*(3*M*B)*B = D*M*B*B by unfold D; ring))
    apply (pow_le_pow_left₀ (abs_nonneg _) h2 k).trans
    rw [mul_pow,pow_add,←mul_assoc]
    have e := abs_of_pos (by positivity : 0 < D*M*B)
    have H := power hb hM hkd hD e.le
    rw [e] at H
    exact mul_le_mul_of_nonneg_right H (by positivity)

end Graviterra.Isolation.Framing

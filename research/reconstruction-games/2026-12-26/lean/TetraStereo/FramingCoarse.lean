module
public import TetraStereo.FramingLimit
/-! # Graviterra · Integer equilibrium with a compressed support kernel

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {x : Word d} {g : Gaps d k} {μ : Idx k → ℤ} {H W B : ℤ}

def centered (g : Gaps d k) (μ : Idx k → ℤ) := ∀ i, ∑ a, μ a*g a i = 0

theorem eval (g : Gaps d k) (μ : Idx k → ℤ) (w : Word d) :
    (∑ a, μ a*score (g a) w) = ∑ i, (∑ a, μ a*g a i)*w i := by
  simp only [score,mul_sum,sum_mul,mul_assoc];rw [sum_comm]

theorem square {z : Fin 0 → Word d} (h : Frame x g z μ H W) :
    ∀ w, (∀ a, 0 ≤ score (g a) w) ↔ ray x w := by
  intro w
  have e : ∑ a, μ a * score (g a) w = 0 := by
    rw [eval]
    exact sum_eq_zero fun i _ => by rw [Fintype.sum_option,h.balance i,zero_mul]
  rw [← h.kernel]
  constructor
  · intro hh
    have hz := (sum_eq_zero_iff_of_nonneg fun a _ =>
      mul_nonneg (h.pos a).le (hh a)).mp e
    exact ⟨fun j => (mul_eq_zero.mp (hz (some j) (mem_univ _))).resolve_left (h.pos _).ne',
      fun j => Fin.elim0 j⟩
  · rintro ⟨hh,_⟩ (_|j)
    · rw [Fintype.sum_option] at e
      simp only [hh,mul_zero,sum_const_zero,add_zero] at e
      exact le_of_eq ((mul_eq_zero.mp e).resolve_left (h.pos _).ne').symm
    · exact (hh j).ge

theorem compressed {z : Fin l → Word d} (h : Frame x g z μ H W) :
    ∃ C : ℤ, 0 < C ∧ ∀ B, size x ≤ B →
      ∃ (f : Gaps d k) (M : ℤ), respects g f ∧ centered f μ ∧
        (∀ w, valid B w → ((∀ a, 0 ≤ score (f a) w) ↔ ray x w)) ∧
        0 < M ∧ M^k ≤ C*B^l ∧ ∀ a i, |f a i| ≤ M := by
  have hH := h.hpos
  by_cases hl : l = 0
  · subst l
    refine ⟨H^k,by positivity,fun _ _ =>
      ⟨g,H,fun _ _ _ e => e,?_,fun w _ => square h w,hH,by simp,h.upper⟩⟩
    intro i;rw [Fintype.sum_option,h.balance]
  have hL : 0 < l := Nat.pos_of_ne_zero hl
  have hw := (h.pos none).trans_le (h.cap none)
  let D := err k l H W
  have hD : 0 ≤ D := by unfold D err; positivity
  let U := W*H+D
  have hU : 0 < U := by unfold U; positivity
  refine ⟨U^k*((2*D+2)^k*H)^l, by positivity,fun B hB => ?_⟩
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => h.xpos i) univ_nonempty) hB
  obtain ⟨b,hc,hx',hb'⟩ := base_exists h.kpos hH hb (C:=2*D) (by omega)
  have hp : 0 < b := by omega
  obtain ⟨ho,hbound⟩ := h.bound hp hL hc
  refine ⟨weighted b g z μ,U*b^l,ho,?_,fun _ hv => h.zero hp hx' hv,by positivity,?_,hbound⟩
  · intro i
    rw [Fintype.sum_option]
    simp only [weighted,mul_neg,mul_sum]
    rw [neg_add_eq_zero]
    apply sum_congr rfl
    intros;ring
  · rw [mul_pow,←pow_mul,Nat.mul_comm l k,pow_mul,mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb' l) (by positivity)

theorem coarse (he : EqTest g x) (hx : ∀ i, 0 < x i) (hk : 0 < k) (hkd : k ≤ d) :
    ∃ (μ : Idx k → ℤ) (C : ℤ), (∀ a, 0 < μ a) ∧ 0 < C ∧ ∀ B, size x ≤ B →
      ∃ (f : Gaps d k) (M : ℤ), respects g f ∧ centered f μ ∧
        (∀ w, valid B w → ((∀ a, 0 ≤ score (f a) w) ↔ ray x w)) ∧
        0 < M ∧ M^k ≤ C*B^(d-k) ∧ ∀ a i, |f a i| ≤ M := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hkd
  obtain ⟨f,z,u,H,W,hF,hf⟩ := int_exists x he hx hk
  obtain ⟨C,hC,h⟩ := compressed hF
  refine ⟨u,C,hF.pos,hC,fun B hB => ?_⟩
  obtain ⟨v,M,hv,ht,hz,hm,hM,ha⟩ := h B hB
  exact ⟨v,M,hf.trans hv,ht,hz,hm,by simpa using hM,ha⟩

end Graviterra.Isolation.Framing

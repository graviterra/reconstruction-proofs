module
public import TetraStereo.FramingEscalate
/-! # Graviterra · Tie breaking on any finite set of additional labels

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {A : Type*} {B q M : ℤ}
variable {p : A → ℤ}

theorem assign [Fintype A] : ∃ (p : A → ℤ) (q : ℤ), Function.Injective p ∧
    0 < q ∧ ∀ a, 0 < p a ∧ p a ≤ q := by
  let e := Fintype.equivFin A
  refine ⟨fun a => (e a).val+1, Fintype.card A+1,?_,by positivity,fun a => ?_⟩
  · intro a b h
    exact e.injective (Fin.ext (by simpa using h))
  · have := (e a).isLt
    dsimp;omega

theorem compare (hp : ∀ a, 0 < p a ∧ p a ≤ q) {n : ℤ} (hn : 0 < n) (hb : n ≤ B)
    {u v : ℤ} (h : u < v) (a b : A) :
    (q*B+1)*u + p a*n < (q*B+1)*v + p b*n := by
  have h₁ := mul_pos (hp b).1 hn
  have h₂ := mul_le_mul (hp a).2 hb hn.le ((hp a).1.le.trans (hp a).2)
  have h₃ := mul_pos ((hp b).1.trans_le (hp b).2) (hn.trans_le hb)
  nlinarith [mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega)
    (show 0 ≤ q*B+1 by omega)]

theorem priority_all (hp : ∀ a, 0 < p a ∧ p a ≤ q) (hi : Function.Injective p)
    {n : ℤ} (hn : 0 < n) (hb : n ≤ B) (s : A → ℤ) :
    let F := fun a => (q*B+1)*s a + p a*n
    (∀ a, F a ≠ 0) ∧ Function.Injective F ∧ (∀ a, 0 < F a ↔ 0 ≤ s a) := by
  have hs (a) := priority_sign (u:=s a) (mul_pos (hp a).1 hn)
    (mul_le_mul (hp a).2 hb hn.le ((hp a).1.le.trans (hp a).2))
  refine ⟨fun a => ?_,fun a b h => ?_,fun a => (hs a).1⟩
  · dsimp
    have := hs a;omega
  · dsimp at h
    rcases lt_trichotomy (s a) (s b) with lt|eq|gt
    · exact ((compare hp hn hb lt a b).ne h).elim
    · rw [eq,add_right_inj] at h
      exact hi (mul_right_cancel₀ hn.ne' h)
    · exact ((compare hp hn hb gt b a).ne h.symm).elim

theorem rank_entry (hp : ∀ a, 0 < p a ∧ p a ≤ q) (hb : 0 < B)
    {u v : ℤ} (h : u < v) (a b : A) :
    (q*B+1)*u + p a < (q*B+1)*v + p b := by
  simpa using compare hp zero_lt_one hb h a b

theorem entry (hp : ∀ a, 0 < p a ∧ p a ≤ q) (hb : 0 < B) (hm : 0 < M)
    {u : ℤ} (hu : |u| ≤ M) (a : A) :
    |(q*B+1)*u + p a| ≤ (2*q+1)*M*B := by
  have hq := (hp a).1.trans_le (hp a).2
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < q*B+1),abs_of_pos (hp a).1]
  have h1 : q ≤ q*M*B :=
    (le_mul_of_one_le_right hq.le hm).trans (le_mul_of_one_le_right (by positivity) hb)
  have h2 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ q*B+1)
  linarith [(hp a).2,le_mul_of_one_le_right hm.le (show 1 ≤ B by omega)]

theorem power {C D u : ℤ} (hb : 0 < B) (hM : M^k ≤ C*B^(d-k))
    (hkd : k ≤ d) (hD : 0 < D) (hu : |u| ≤ D*M*B) :
    |u|^k ≤ D^k*C*B^d := by
  apply (pow_le_pow_left₀ (abs_nonneg _) hu k).trans
  rw [mul_pow,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ D^k)) (by positivity))
  rw [←mul_assoc,mul_assoc,←pow_add,Nat.sub_add_cancel hkd]

end Graviterra.Isolation.Framing

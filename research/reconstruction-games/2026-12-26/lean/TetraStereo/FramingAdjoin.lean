module
public import TetraStereo.FramingPriority
/-! # Graviterra · Strict orders after adjoining an extra, always-last rival

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {x c : Word d} {g : Gaps d k} {u : Idx k → ℤ} {z B q M : ℤ}
variable {p : Option (Idx k) → ℤ}

def distinct (g : Gaps d k) (u : Idx k → ℤ) (c : Word d) (z B : ℤ) :=
  ∀ (w : Word d) (v : ℤ), 0 < size w + v → size w + v ≤ B →
    let F := fun a : Option (Idx k) =>
      a.elim (score c w + z*v) (fun i => score (g i) w + u i*v)
    (∀ a, F a ≠ 0) ∧ Function.Injective F

theorem adjoin (hp : ∀ a, 0 < p a ∧ p a ≤ q) (hi : Function.Injective p)
    (hm : 0 < M) (hb : 0 < B)
    (hz : ∀ w, valid B w → ((∀ a, 0 ≤ score (g a) w) ↔ ray x w)) (u : Idx k → ℤ) :
    let f := adjust g (fun j => p (some j)) B q
    let c : Word d := fun _ => (q*B+1)*(M+1)+p none
    let t := fun j => (q*B+1)*u j+p (some j)
    let z := (q*B+1)*(-((M+1)*B+1))+p none
    augmented f t c x z B ∧ distinct f t c z B := by
  intro f c t z
  have h (w : Word d) (v : ℤ) (h₁ : 0 < size w + v) (h₂ : size w + v ≤ B) :
      let s := fun a : Option (Idx k) =>
        a.elim ((M+1)*size w - ((M+1)*B+1)*v) (fun j => score (g j) w + u j*v)
      let F := fun a : Option (Idx k) =>
        a.elim (score c w + z*v) (fun j => score (f j) w + t j*v)
      (∀ a, F a ≠ 0) ∧ Function.Injective F ∧ (∀ a, 0 < F a ↔ 0 ≤ s a) := by
    intro s F
    have e : F = fun a => (q*B+1)*s a + p a*(size w+v) := by
      funext a
      cases a with
      | none =>
        have hs : score c w = ((q*B+1)*(M+1)+p none) * size w := by
          simp only [score,c,size,mul_sum]
        simp only [F,s,Option.elim_none,hs,z];ring
      | some j =>
        simp only [F,s,Option.elim_some,t,f,adjust_eval];ring
    rw [e]
    exact priority_all hp hi h₁ h₂ s
  refine ⟨fun w v hw hv h₁ h₂ => ?_,fun w v h₁ h₂ =>
    ⟨(h w v h₁ h₂).1,(h w v h₁ h₂).2.1⟩⟩
  have he := (h w v h₁ h₂).2.2
  by_cases ev : v = 0
  · subst v
    simp only [add_zero] at h₁ h₂
    have hc := (he none).mpr (by
      simp only [Option.elim_none,mul_zero,sub_zero]
      positivity)
    have hj (j : Idx k) := he (some j)
    simp only [Option.elim_none,Option.elim_some,mul_zero,add_zero] at hj hc ⊢
    simp only [hc,hj,hz w ⟨hw,h₁,h₂⟩,and_true]
  · have e₁ : (M+1)*size w < ((M+1)*B+1)*v := by
      apply lt_of_lt_of_le _ (le_mul_of_one_le_right (by positivity) (show 1 ≤ v by omega))
      nlinarith
    have hc : ¬ 0 < score c w + z*v := mt (he none).mp (not_le.mpr (sub_neg.mpr e₁))
    simp [hc,ev]

end Graviterra.Isolation.Framing

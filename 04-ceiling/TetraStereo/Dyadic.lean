module
public import TetraStereo.Descent
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Module

@[expose] public section
/-!
# Graviterra · Dyadic expansion of every strict winner
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Ceiling
open Finset
open scoped Classical
variable {J : Type}

theorem dyadic [Fintype J] (A : Set (Pt J)) (finite : A.Finite)
    (strict : Pt J → Prop) (endpt : Pt J)
    (step : ∀ x, strict x → ∃ p ∈ A, ∃ y, strict y ∧ y + y = x + p)
    (finish : ∀ x, strict x → Hull A x → x = endpt)
    (x : Pt J) (hx : strict x) :
    ∃ n : ℕ, ∃ t : ℕ → Pt J, (∀ i < n, t i ∈ A) ∧
      x = endpt + ∑ i ∈ range n, (2:ℤ)^i • (endpt - t i) := by
  let rep := fun z => ∃ n : ℕ, ∃ t : ℕ → Pt J, (∀ i < n, t i ∈ A) ∧
      z = endpt + ∑ i ∈ range n, (2:ℤ)^i • (endpt - t i)
  let bad := fun z => strict z ∧ ¬rep z
  have descent : ∀ z, bad z → ∃ p ∈ A, ∃ y, bad y ∧ y + y = z + p := by
    rintro z ⟨hz,out⟩
    obtain ⟨p,hp,y,hy,e⟩ := step z hz
    refine ⟨p,hp,y,⟨hy,?_⟩,e⟩
    rintro ⟨n,t,mem,eq⟩
    apply out
    let u : ℕ → Pt J := fun i => Nat.casesOn (motive := fun _ => Pt J) i p t
    refine ⟨n+1,u,?_,?_⟩
    · rintro (_|i) hi
      · exact hp
      exact mem i (by omega)
    have ts : (∑ i ∈ range n, (2:ℤ)^(i+1) • (endpt - u (i+1))) =
        (2:ℤ) • ∑ i ∈ range n, (2:ℤ)^i • (endpt - t i) := by
      rw [smul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_succ',mul_smul]
    rw [sum_range_succ',ts,pow_zero,one_smul]
    change z = endpt + (_ + (endpt - p))
    rw [two_smul]
    apply add_right_cancel (b := p)
    rw [← e,eq]
    abel
  change rep x
  by_contra h
  obtain ⟨z,⟨hz,out⟩,hull⟩ := parityDescent A finite bad descent ⟨x,hx,h⟩
  exact out ⟨0,fun _ => endpt,fun i hi => (Nat.not_lt_zero i hi).elim,by simpa using finish z hz hull⟩

end Graviterra.Ceiling

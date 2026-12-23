module
public import TetraStereo.Prefix
public import Mathlib.Data.Fintype.Pi
@[expose] public section
/-! Graviterra · Coding a simultaneous law in the sample space of Theorem 17.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) -/
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical

universe u v
variable {I : Type u} [Fintype I] [DecidableEq I] {J : Type v} [Fintype J]

theorem coded {G : Graph I} {r : I → ℕ} {t : I → ℝ} (law : Law G r t) :
    ∃ n : ℕ, ∃ p : (I → Fin n) → ℝ, ∃ f : (I → Fin n) → I → ℕ,
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧ (∀ a, Function.Injective (f a)) ∧
        ∀ i, (∑ a, p a * loaded G r (f a) i) ≤ t i := by
  obtain ⟨A,fa,p,f,np,mass,inj,cost⟩ := law
  have : Nonempty A := by
    by_contra! h
    simp at mass
  cases isEmpty_or_nonempty I with
  | inl e =>
    refine ⟨1,fun _ => 1,fun _ _ => 0,?_,?_,?_,?_⟩
    · intro a; exact zero_le_one
    · simp
    · exact fun _ i => isEmptyElim i
    · exact fun i => isEmptyElim i
  | inr h =>
    obtain ⟨i₀⟩ := h
    let n := Fintype.card A
    let idx : A → I → Fin n := fun a _ => Fintype.equivFin A a
    have hidx : Function.Injective idx := fun _ _ e =>
      (Fintype.equivFin A).injective (congrFun e i₀)
    let P (b : I → Fin n) := ∑ a, if idx a = b then p a else 0
    let F (b : I → Fin n) := f (Function.invFun idx b)
    have trans (x : (I → Fin n) → ℝ) :
        ∑ b, P b * x b = ∑ a, p a * x (idx a) := by
      unfold P
      simp only [sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      simp
    refine ⟨n,P,F,?_,?_,fun b => inj _,?_⟩
    · intro b
      apply sum_nonneg
      intro a _
      split
      · exact np a
      · exact le_rfl
    · simpa only [mul_one,mass] using trans (fun _ => 1)
    intro i
    rw [trans (fun b => (loaded G r (F b) i : ℝ))]
    simpa only [F,Function.leftInverse_invFun hidx _] using cost i


theorem supported_order {I Z : Type*} [Fintype I] [Fintype Z]
    (P : Z → ℝ) (x : Z → I → ℕ) (N c : I → ℕ)
    (np : ∀ z, 0 ≤ P z) (mass : ∑ z, P z = 1)
    (bound : ∀ i, ∑ z, P z * x z i ≤ N i) :
    ∃ z, P z ≠ 0 ∧ (∑ i, c i * x z i) ≤ ∑ i, c i * N i := by
  have price : (∑ z, P z * (∑ i, c i * x z i : ℕ)) ≤
      ∑ z, P z * (∑ i, c i * N i : ℕ) := by
    rw [←sum_mul,mass,one_mul]
    simp only [Nat.cast_sum,Nat.cast_mul,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    simpa only [mul_sum,mul_left_comm] using
      mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg (α := ℝ) (c i))
  by_contra! neg
  have ex : ∃ z, P z ≠ 0 := by
    by_contra! zero
    simp [zero] at mass
  obtain ⟨z,hz⟩ := ex
  refine price.not_gt (sum_lt_sum ?_ ⟨z,mem_univ _,mul_lt_mul_of_pos_left
    (Nat.cast_lt.mpr (neg z hz)) (lt_of_le_of_ne (np z) (Ne.symm hz))⟩)
  intro a _
  by_cases ha : P a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (neg a ha).le) (np a)
end Graviterra.Delay.Prefix
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical

theorem detailed {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (G : Graph I) (g : I → J → ℝ) (r M : I → ℕ)
    (h : Law G r (fun i => M i))
    (bound : ∀ i, M i ≤ (P g i).card) :
    ∃ n : ℕ, ∃ p : (I → Fin n) → ℝ, ∃ f x : (I → Fin n) → I → ℕ,
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧ (∀ a, Function.Injective (f a)) ∧
      (∀ a, ∀ i, x a i =
        (1 + r i) + ∑ k, if f a k < f a i then G.q k i * x a k else 0) ∧
      (∀ i, (∑ a, p a * x a i) ≤ M i ∧ M i ≤ (P g i).card) ∧
      ∀ c : I → ℕ, ∃ a, p a ≠ 0 ∧ (∑ i, c i * x a i) ≤ ∑ i, c i * M i := by
  obtain ⟨n,p,f,np,mass,inj,cost⟩ := coded h
  refine ⟨n,p,f,fun a => loaded G r (f a),np,mass,inj,?_,fun i => ⟨cost i,bound i⟩,?_⟩
  · intro a i
    dsimp only
    rw [loaded]
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [dite_eq_ite,G.symm j i]
  exact fun c => supported_order p (fun a => loaded G r (f a)) M c np mass cost

end Graviterra.Delay.Prefix

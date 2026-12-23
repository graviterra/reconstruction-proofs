module
public import TetraStereo.SmoothScores

/-!
# Graviterra · Tangent cone and primitive edge directions
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
namespace Graviterra.Models
open Replication.Descent
open Replication.Fourteen (P row dot val4 axis ones len length4)
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

open Finset

theorem orthant (k : Fin 3) (x : Fin 4 → ℝ) : Tangent k x ↔ ∀ j, 0 ≤ x j := by
  constructor
  · rintro ⟨f,p,h⟩ j
    rw [h j]
    refine sum_nonneg fun i _ => mul_nonneg (p i) ?_
    have t := (digit_bound k _ ⟨i,rfl⟩ j).2
    exact_mod_cast sub_nonneg.mpr t
  intro hx
  choose r hr using (show ∀ j, ∃ i, digit k i = q - axis j from anchors k)
  refine ⟨fun i => ∑ l, if i = r l then x l else 0,?_,?_⟩
  · intro i
    exact sum_nonneg fun l _ => by split <;> simp [hx]
  intro j
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul,hr,axis, mul_ite]

/-- A nonzero generator whose decompositions in the cone all lie on its ray. -/
def Extreme (k : Fin 3) (x : Fin 4 → ℝ) : Prop :=
  Tangent k x ∧ x ≠ 0 ∧ ∀ u v, Tangent k u → Tangent k v → u + v = x →
    ∃ c : ℝ, 0 ≤ c ∧ u = c • x

theorem rays (k : Fin 3) (x : Fin 4 → ℝ) : Extreme k x ↔
    ∃ i : Fin 4, ∃ a : ℝ, 0 < a ∧ ∀ j, x j = if j = i then a else 0 := by
  simp only [Extreme,orthant]
  constructor
  · rintro ⟨p,ne,ext⟩
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact ne (funext h)
    have hp := lt_of_le_of_ne (p i) (Ne.symm hi)
    let u : Fin 4 → ℝ := fun j => if j = i then x i else 0
    have h₁ : ∀ j, 0 ≤ u j := by intro j; unfold u; split <;> simp [p]
    have h₂ : ∀ j, 0 ≤ (x - u) j := by
      intro j
      by_cases e : j = i
      · simp [u,e]
      simp [u,e,p]
    obtain ⟨c,_,ec⟩ := ext u (x-u) h₁ h₂ (add_sub_cancel _ _)
    have e := congrFun ec i
    simp [u] at e
    have ec' : c = 1 := mul_right_cancel₀ hi (e.symm.trans (one_mul _).symm)
    rw [ec',one_smul] at ec
    exact ⟨i,x i,hp,fun j => congrFun ec.symm j⟩
  rintro ⟨i,a,p,h⟩
  have hi : x i = a := by simp [h]
  refine ⟨fun j => by rw [h]; split <;> simp [p.le],fun eq => ?_,?_⟩
  · rw [eq,Pi.zero_apply] at hi
    exact p.ne hi
  intro u v pu pv e
  refine ⟨u i / a,div_nonneg (pu i) p.le,?_⟩
  funext j
  rw [Pi.smul_apply,smul_eq_mul,h j]
  split
  · rename_i e'
    rw [e',div_mul_cancel₀ _ p.ne']
  rename_i ne
  rw [mul_zero]
  have t := congrFun e j
  simp only [Pi.add_apply,h,ite_eq_right ne] at t
  linarith [pu j,pv j]

/-- The actual four edges from the top have primitive lattice steps. -/
theorem at_top (k : Fin 3) (x : P) (hx : x ∈ D k) :
    Extreme k (fun j => ((q j - x j : ℤ) : ℝ)) ↔ ∃ i, x = q - axis i := by
  rw [rays]
  constructor
  · rintro ⟨i,a,hp,h⟩
    have table : ∀ t l i, (0 < q i - digit t l i) →
        (∀ j, j ≠ i → q j - digit t l j = 0) → ∀ j, digit t l j = (q - axis i) j := by decide
    obtain ⟨l,rfl⟩ := hx
    have he := h i
    rw [ite_eq_left rfl] at he
    refine ⟨i,funext (table k l i ?_ ?_)⟩
    · rw [← he] at hp
      exact_mod_cast hp
    intro j ne
    have h' := h j
    rw [ite_eq_right ne] at h'
    exact_mod_cast h'
  rintro ⟨i,rfl⟩
  refine ⟨i,1,one_pos,?_⟩
  intro j
  by_cases ne : j = i <;> simp [axis,ne]

theorem basis_expansion (v : P) :
    ∃! c : Fin 4 → ℤ, v = ∑ i, c i • axis i := by
  have read (c : Fin 4 → ℤ) : (∑ i, c i • axis i) = c := by
    funext j
    simp [axis,mul_ite]
  refine ⟨v,(read v).symm,?_⟩
  intro c e
  exact (read c).symm.trans e.symm

#print axioms orthant
#print axioms rays
#print axioms at_top
#print axioms basis_expansion
end Graviterra.Models

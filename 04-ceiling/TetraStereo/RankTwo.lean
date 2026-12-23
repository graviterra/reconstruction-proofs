module
public import TetraStereo.Extension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Two independent winners and five contacts in three dimensions

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

noncomputable section
open Finset
namespace Graviterra.Extension
namespace Two

abbrev X := Fin 3 → ℤ

def v : Fin 5 → X :=
  ![![1,0,0],![1,1,0],![1,0,1],![1,1,1],![2,1,-1]]

def q : Fin 2 → X := ![![2,1,0],![2,0,1]]

def g (i : Fin 5) : X →ₗ[ℤ] ℤ where
  toFun p := ![2*p 1+p 2, 3*(p 0-p 1)+p 2, 3*(p 0-p 2)+p 1, 2*p 0-p 1-p 2,p 0+2*p 2] i
  map_add' p q := by fin_cases i <;> simp <;> ring
  map_smul' a p := by fin_cases i <;> simp <;> ring

variable (a C u t : ℤ)
def P (p : X) : X :=
  ![p 0 + p 1, u*p 0 + p 2, (C-u-1)*p 0+(a-1)*(p 1+p 2)]

def R (y : X) := t * (y 2 - (a-1)*(y 0+y 1))

def back : X →ₗ[ℤ] X where
  toFun y := ![R a t y,y 0 - R a t y,y 1 - u*R a t y]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [R] <;> ring
  map_smul' d x := by
    funext i
    fin_cases i <;> simp [R] <;> ring

lemma inverse (det : C-a*(u+1) = t) (pm : t = 1 ∨ t = -1) (p : X) :
    back a u t (P a C u p) = p := by
  funext i
  fin_cases i <;> simp [back,P,R] <;>
    rw [show C=t+a*(u+1) by linarith] <;> rcases pm with rfl|rfl <;> ring

lemma direct (det : C-a*(u+1) = t) (pm : t = 1 ∨ t = -1) (p : X) :
    P a C u (back a u t p) = p := by
  funext i
  fin_cases i <;> simp [P,back,R]; rw [show C=t+a*(u+1) by linarith];
  rcases pm with rfl|rfl <;> ring

lemma total (p : X) : (∑ i, P a C u p i) = C*p 0 + a*(p 1+p 2) := by
  simp [Fin.sum_univ_succ,P]
  ring

lemma signs : (∀ i, g i (v i) = 0) ∧
    (∀ i j, i ≠ j → 0 < g i (v j)) ∧ (∀ i w, 0 < g i (q w)) := by decide +kernel

lemma exclude (ha : 1 ≤ a) (h : 4*a < C) (p : X)
    (strict : ∀ i, 0 < g i p) (cost : C*p 0 + a*(p 1+p 2) ≤ 2*C+a) :
    ∃ w, p = q w := by
  have e₀ : 0 < 2*p 1 + p 2 := strict 0
  have e₁ : 0 < 3*(p 0-p 1)+p 2 := strict 1
  have e₂ : 0 < 3*(p 0-p 2)+p 1 := strict 2
  have e₃ : 0 < 2*p 0-p 1-p 2 := strict 3
  have e₄ : 0 < p 0+2*p 2 := strict 4
  have upper : p 0 ≤ 2 := by
    by_contra! bad
    have cmp := mul_le_mul_of_nonneg_left (show 3 ≤ p 0 by omega)
      (show 0 ≤ 4*C-a by omega)
    have inc := mul_le_mul_of_nonneg_left (show 0 ≤ p 0 + 4*(p 1+p 2) by omega) (show 0 ≤ a by omega)
    linarith
  have two : p 0 = 2 := by omega
  have yz : p 1 + p 2 ≤ 1 := by
    rw [two] at cost
    by_contra! bad
    linarith [mul_lt_mul_of_pos_left bad (show 0 < a by omega)]
  rcases (show p 1 = 1 ∨ p 1 = 0 by omega) with h|h
  · exact ⟨0,by funext i;fin_cases i <;> norm_num [q] <;> omega⟩
  · exact ⟨1,by funext i;fin_cases i <;> norm_num [q] <;> omega⟩

lemma choose {T : ℤ} (k : ℕ) (big : 9*(3+(k:ℤ))+21 ≤ T) :
    ∃ a C u t : ℤ, 1 ≤ a ∧ a ≤ 4 ∧ 2*C+a = T ∧
      C-a*(u+1) = t ∧ (t=1 ∨ t= -1) ∧ 2 ≤ u ∧ 4*a < C ∧
      (2*(k:ℤ)+1 < u ∧ 0 < C-u-1 ∨ 2*k < C-u-1) := by
  by_cases z : T%2 = 1
  · refine ⟨1,T/2,T/2-2,1,?_⟩
    omega
  by_cases y : T%4 = 0
  · refine ⟨2,T/2-1,T/4-2,1,?_⟩
    omega
  by_cases x : T%8 = 2
  · refine ⟨4,T/2-2,T/8-1,-1,?_⟩
    omega
  refine ⟨4,T/2-2,T/8-1,1,?_⟩
  omega


lemma rank (hu : 2 ≤ u) :
    LinearIndependent ℝ (fun w i => (P a C u (q w) i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  have A := congrFun h 0
  have B := congrFun h 1
  norm_num [Fin.sum_univ_succ,P,q] at A B
  have z : (2*(u:ℝ)+3) * f 1 = 0 := by linear_combination 3*B - 2*(u:ℝ)*A
  have p : (0:ℝ) < 2*u+3 := by exact_mod_cast (show (0:ℤ) < 2*u+3 by omega)
  have e := (mul_eq_zero.mp z).resolve_left p.ne'
  intro i
  fin_cases i <;> norm_num <;> linarith

end Two
open Two

/-- The five-rival seed in dimension three, with any requested reserve. -/
public theorem rank_two (k : ℕ) (T : ℤ) (time : 9*(3+(k:ℤ))+21 ≤ T) :
    Layer T 3 5 2 k := by
  obtain ⟨a,C,u,t,lo,ha,te,det,pm,hu,large,side⟩ := Two.choose k time
  let F := Two.P a C u
  let h := fun i => (Two.g i).comp (Two.back a u t)
  have gain (i p) : h i (F p) = Two.g i p := by
    simp only [h,F,LinearMap.comp_apply,Two.inverse a C u t det pm]
  obtain ⟨l,ne,positive,priv,win,gap⟩ :
      ∃ l : Fin 3, (0:Fin 3) ≠ l ∧
        (∀ i j, 0 < F (v i) j) ∧ (∀ w j, 0 < F (q w) j) ∧
        (∀ i, (k:ℤ)*F (v i) 0 < F (v i) l) ∧
        (∀ w, (k:ℤ)*F (q w) 0 < F (q w) l) := by
    rcases side with h|h
    · refine ⟨1,by decide,?_,?_,?_,?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> norm_num [F,Two.P,v] <;> omega
      · intro w j
        fin_cases w <;> fin_cases j <;> norm_num [F,Two.P,q] <;> omega
      · intro i
        fin_cases i <;> norm_num [F,Two.P,v] <;> omega
      · intro i
        fin_cases i <;> norm_num [F,Two.P,q] <;> omega
    · refine ⟨2,by decide,?_,?_,?_,?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> norm_num [F,Two.P,v] <;> omega
      · intro w j
        fin_cases w <;> fin_cases j <;> norm_num [F,Two.P,q] <;> omega
      · intro i
        fin_cases i <;> norm_num [F,Two.P,v] <;> omega
      · intro i
        fin_cases i <;> norm_num [F,Two.P,q] <;> omega
  refine ⟨Fin 3,Fin 5,Fin 2,inferInstance,inferInstance,inferInstance,0,l,h,
    fun i => F (v i),fun w => F (q w),by simp,by simp,by simp,ne,positive,priv,win,gap,?_,?_,
    fun i => (gain _ _).trans (signs.1 i),fun i j e =>
      (signs.2.1 i j e).trans_eq (gain _ _).symm,
    fun i w => (signs.2.2 i w).trans_eq (gain _ _).symm,?_,Two.rank a C u hu⟩
  · intro i
    dsimp only [F]
    rw [Two.total]
    fin_cases i <;> norm_num [v] <;> omega
  · intro w
    dsimp only [F]
    rw [Two.total]
    fin_cases w <;> norm_num [q] <;> omega
  intro p cost strict
  have bill := Two.total a C u (Two.back a u t p)
  rw [Two.direct a C u t det pm] at bill
  obtain ⟨w,eq⟩ := Two.exclude a C lo large (Two.back a u t p) strict (by omega)
  exact ⟨w,(Two.direct a C u t det pm p).symm.trans (congrArg F eq)⟩

#print axioms rank_two

end Graviterra.Extension

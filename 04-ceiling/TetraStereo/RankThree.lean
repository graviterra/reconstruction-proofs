module
public import TetraStereo.Extension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three independent winners and four contacts in three dimensions

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

We work directly in the integral coordinates n, t, z of the companion
note. For even target costs the determinant-one parameters admit
explicit choices according to the residue of the cost modulo eight.
-/

noncomputable section
open Finset
namespace Graviterra.Extension
namespace Three

abbrev X := Fin 3 → ℤ

def Parameters (T : ℤ) (k : ℕ) (A B r s h Y : ℤ) : Prop :=
  A+B=T ∧ A*s-B*r=1 ∧ h+2*Y+2=T ∧
  0 < r ∧ 0 < s ∧ 2*r < A ∧ 2*s < B ∧ 2 ≤ h ∧ 2 ≤ Y ∧
  (((k:ℤ)*r < A-2*r ∧ k*s < B-2*s ∧ k*(Y+1) < h-1) ∨
    ((k:ℤ)*(A-2*r) < r ∧ k*(B-2*s) < s ∧ k*(h+2) < Y-1))

theorem choose (T : ℤ) (k : ℕ) (time : 9*(3+(k:ℤ))+21 ≤ T) :
    ∃ A B r s h Y : ℤ, Parameters T k A B r s h Y := by
  by_cases odd : T % 2 = 1
  · refine ⟨T/2+1,T/2,1,1,T-6,2,?_⟩
    unfold Parameters
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
      Or.inl ⟨by omega,by omega,by omega⟩⟩
  by_cases m : T % 4 = 0
  · let z := T/4
    refine ⟨2*(z-1)+1,2*z+1,z-1,z,2,T/2-2,?_⟩
    unfold Parameters
    refine ⟨by omega,by ring,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
      Or.inr ⟨?_,?_,?_⟩⟩ <;> ring_nf <;> omega
  by_cases r : T % 8 = 2
  · let z := T/8
    refine ⟨2*(3*z-1)+3,2*z+1,3*z-1,z,2,T/2-2,?_⟩
    unfold Parameters
    refine ⟨by omega,by ring,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
      Or.inr ⟨?_,?_,?_⟩⟩ <;> ring_nf <;> omega
  let z := T/8
  refine ⟨2*z+1,2*(3*z+1)+3,z,3*z+1,2,T/2-2,?_⟩
  unfold Parameters
  refine ⟨by omega,by ring,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    Or.inr ⟨?_,?_,?_⟩⟩ <;> ring_nf <;> omega

variable (T A B r s h Y : ℤ)
def x (p : X) := (s-B)*p 0 + B*p 1
def y (p : X) := (A-r)*p 0 - A*p 1
def bill (p : X) := p 0 + (T-1)*p 2

def g (i : Fin 4) : X →ₗ[ℤ] ℤ where
  toFun p := ![y A r p + 3*T*p 2, x B s p + 3*T*p 2,p 0+p 1,p 0-p 1+p 2] i
  map_add' p q := by fin_cases i <;> simp [x,y] <;> ring
  map_smul' d p := by fin_cases i <;> simp [x,y] <;> ring

def v : Fin 4 → X := ![![A,A-r,0],![B,B-s,0],![0,0,1],![0,1,1]]
def q : Fin 3 → X := ![![T,T-(r+s),0],![1,0,1],![1,1,1]]

def P (p : X) : X :=
  ![2*p 1-p 0+h*p 2,p 0-p 1+Y*p 2,p 0-p 1+(Y+1)*p 2]

def back : X →ₗ[ℤ] X where
  toFun w :=
    ![w 0 + 2*w 1 - (h+2*Y)*(w 2-w 1), w 0+w 1 - (h+Y)*(w 2-w 1), w 2-w 1]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' d a := by funext i; fin_cases i <;> simp <;> ring

lemma inverse (p : X) : back h Y (P h Y p) = p := by
  funext i
  fin_cases i <;> simp [back,P] <;> ring

lemma direct (w : X) : P h Y (back h Y w) = w := by
  funext i
  fin_cases i <;> simp [back,P] <;> ring

lemma total (sum : h+2*Y+2=T) (p : X) : ∑ i, P h Y p i = bill T p := by
  simp [P,bill,Fin.sum_univ_succ,←sum]
  ring

lemma eqvec (a : X) (b c d : ℤ) (h0 : a 0=b) (h1 : a 1=c) (h2 : a 2=d) :
    a = ![b,c,d] := by
  funext i
  fin_cases i <;> norm_num <;> assumption

lemma exclude {k : ℕ} (param : Parameters T k A B r s h Y)
    (p : X) (strict : ∀ i, 0 < g T A B r s i p) (cost : bill T p ≤ T) :
    ∃ w, p = q T r s w := by
  obtain ⟨add,det,_,pr,ps,ar,bs,_,_,_⟩ := param
  have px : 0 < x B s p + 3*T*p 2 := strict 1
  have py : 0 < y A r p + 3*T*p 2 := strict 0
  have e₀ : 0 < p 0+p 1 := strict 2
  have e₁ : 0 < p 0-p 1+p 2 := strict 3
  have eq : A*x B s p + B*y A r p = p 0 := by
    unfold x y
    linear_combination p 0 * det
  have d : (A-r)*x B s p + (B-s)*y A r p = p 1 := by
    unfold x y
    linear_combination p 1 * det
  unfold bill at cost
  rcases lt_trichotomy (p 2) 0 with z|z|z
  · have h₀ : 3*T ≤ -(3*T*p 2) := by
      linarith [mul_le_mul_of_nonneg_left (show p 2 ≤ -1 by omega) (show 0 ≤ T by omega)]
    have a₀ := le_mul_of_one_le_left (show 0 ≤ x B s p by omega) (show 1 ≤ A by omega)
    have b₀ := le_mul_of_one_le_left (show 0 ≤ y A r p by omega) (show 1 ≤ B by omega)
    linarith
  · rw [z,mul_zero,add_zero] at px py cost
    have a₀ := mul_le_mul_of_nonneg_left (show 1 ≤ x B s p by omega) (show 0 ≤ A by omega)
    have b₀ := mul_le_mul_of_nonneg_left (show 1 ≤ y A r p by omega) (show 0 ≤ B by omega)
    have ex : x B s p = 1 := by
      by_contra! bad
      linarith [mul_le_mul_of_nonneg_left (show 2 ≤ x B s p by omega) (show 0 ≤ A by omega)]
    have ey : y A r p = 1 := by
      by_contra! bad
      linarith [mul_le_mul_of_nonneg_left (show 2 ≤ y A r p by omega) (show 0 ≤ B by omega)]
    rw [ex,ey] at d
    exact ⟨0,eqvec _ _ _ _ (by linarith) (by linarith) z⟩
  · have one : p 2 = 1 := by
      by_contra! bad
      linarith [mul_le_mul_of_nonneg_left (show 2 ≤ p 2 by omega) (show 0 ≤ 2*T-3 by omega)]
    rw [one,mul_one] at cost
    rcases (show p 1 = 0 ∨ p 1 = 1 by omega) with t|t
    · exact ⟨1,eqvec _ _ _ _ (by omega) t one⟩
    · exact ⟨2,eqvec _ _ _ _ (by omega) t one⟩


lemma signs {k : ℕ} (param : Parameters T k A B r s h Y) :
    (∀ i, g T A B r s i (v A B r s i) = 0) ∧
    (∀ i j, i ≠ j → 0 < g T A B r s i (v A B r s j)) ∧
    (∀ i w, 0 < g T A B r s i (q T r s w)) := by
  obtain ⟨add,det,_,pr,ps,ar,bs,_,_,_⟩ := param
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [g,v,x,y] <;> ring
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | norm_num [g,v,x,y]
    all_goals linarith
  · intro i w
    fin_cases i <;> fin_cases w <;> norm_num [g,q,x,y,←add] <;> linarith

lemma rank (pos : 0 < T) :
    LinearIndependent ℝ (fun w i => (P h Y (q T r s w) i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro f e
  have a := congrFun e 0
  have b := congrFun e 1
  have c := congrFun e 2
  norm_num [Fin.sum_univ_succ,P,q] at a b c
  have d : f 1+f 2 = 0 := by linear_combination c-b
  have eq : (T:ℝ) * f 0 = 0 := by
    linear_combination a+2*b - ((h:ℝ)+2*Y+1)*d
  have z := (mul_eq_zero.mp eq).resolve_left (Int.cast_ne_zero.mpr pos.ne')
  have t : f 1 = 0 := by
    rw [z] at b
    linear_combination b - (Y:ℝ)*d
  intro i
  fin_cases i <;> norm_num <;> linarith

lemma reserve {k : ℕ} (param : Parameters T k A B r s h Y) :
    ∃ i l : Fin 3, i ≠ l ∧
      (∀ j e, 0 < P h Y (v A B r s j) e) ∧
      (∀ j e, 0 < P h Y (q T r s j) e) ∧
      (∀ j, (k:ℤ)*P h Y (v A B r s j) i < P h Y (v A B r s j) l) ∧
      (∀ j, (k:ℤ)*P h Y (q T r s j) i < P h Y (q T r s j) l) := by
  obtain ⟨add,_,_,pr,ps,ar,bs,hh,yy,side⟩ := param
  have vk (j e) : 0 < P h Y (v A B r s j) e := by
    fin_cases j <;> fin_cases e <;> norm_num [P,v] <;> omega
  have qk (j e) : 0 < P h Y (q T r s j) e := by
    fin_cases j <;> fin_cases e <;> norm_num [P,q] <;> omega
  rcases side with ⟨a,b,c⟩|⟨a,b,c⟩
  · refine ⟨1,0,by decide,vk,qk,?_,?_⟩
    · intro j
      fin_cases j <;> norm_num [P,v] <;> linarith [Int.natCast_nonneg k]
    · intro j
      fin_cases j <;> norm_num [P,q,←add] <;> linarith [Int.natCast_nonneg k]
  · refine ⟨0,1,by decide,vk,qk,?_,?_⟩
    · intro j
      fin_cases j <;> norm_num [P,v] <;> linarith [Int.natCast_nonneg k]
    · intro j
      fin_cases j <;> norm_num [P,q,←add] <;> linarith [Int.natCast_nonneg k]

end Three

/-- The four-rival seed in dimension three, attaining full rank. -/
public theorem rank_three (k : ℕ) (T : ℤ) (time : 9*(3+(k:ℤ))+21 ≤ T) :
    Layer T 3 4 3 k := by
  obtain ⟨A,B,r,s,h,Y,param⟩ := Three.choose T k time
  let F := Three.P h Y
  let v := Three.v A B r s
  let q := Three.q T r s
  let G := Three.g T A B r s
  let g := fun i => (G i).comp (Three.back h Y)
  have gain (i p) : g i (F p) = G i p := by
    simp only [g,F,LinearMap.comp_apply,Three.inverse]
  obtain ⟨i,l,ne,pv,pq,rv,rq⟩ := Three.reserve T A B r s h Y param
  obtain ⟨zero,priv,win⟩ := Three.signs T A B r s h Y param
  have ht := param.2.2.1
  refine ⟨Fin 3,Fin 4,Fin 3,inferInstance,inferInstance,inferInstance,i,l,g,
    fun j => F (v j),fun w => F (q w),by simp,by simp,by simp,ne,pv,pq,rv,rq,?_,?_,
    fun j => (gain _ _).trans (zero j),fun j z e => (priv j z e).trans_eq (gain _ _).symm,
    fun j w => (win j w).trans_eq (gain _ _).symm,?_,Three.rank T r s h Y (by omega)⟩
  · intro j
    dsimp only [F]
    rw [Three.total T h Y ht]
    obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := param
    fin_cases j <;> norm_num [Three.bill,v,Three.v] <;> omega
  · intro j
    dsimp only [F]
    rw [Three.total T h Y ht]
    fin_cases j <;> norm_num [Three.bill,q,Three.q]
  intro p cost strict
  have bill := Three.total T h Y ht (Three.back h Y p)
  rw [Three.direct h Y] at bill
  obtain ⟨w,eq⟩ := Three.exclude T A B r s h Y param (Three.back h Y p) strict
      (bill.symm.trans_le cost)
  exact ⟨w,(Three.direct h Y p).symm.trans (congrArg F eq)⟩

#print axioms rank_three

end Graviterra.Extension

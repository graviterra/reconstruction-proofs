module
public import TetraStereo.Extension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two independent first winners and thirteen contacts in dimension four

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The thirteen gains are the face sums of the four-dimensional slice,
omitting contact 2. The exclusion proof bounds the first physical
coordinate by three. Six further bounds reduce the remaining check
to a box of 162 points in the signed lattice.
-/

noncomputable section
open Finset
namespace Graviterra.Extension
namespace SliceTwo
abbrev X := Fin 4 → ℤ

def v : Fin 13 → X := ![
  ![1,1,1,0], ![1,1,2,0], ![1,2,2,2], ![0,1,2,0], ![1,2,1,1],
  ![0,2,1,1], ![0,2,2,1], ![1,1,2,1], ![2,1,2,1], ![1,2,1,0],
  ![0,2,3,0], ![0,3,1,2], ![1,1,1,1]]
def q : Fin 2 → X := ![![1,2,2,1],![2,1,3,1]]

def coeff : Fin 13 → X := ![
  ![-2,1,1,3], ![-1,3,-1,4], ![6,8,-1,-10], ![8,10,-5,-2],
  ![-4,-2,9,-1], ![8,-5,4,6], ![8,5,-2,-6], ![5,7,-3,-6],
  ![-3,4,1,0], ![3,-7,11,8], ![6,-3,2,6], ![5,-1,9,-3], ![-2,3,4,-5]]

def g (i : Fin 13) : X →ₗ[ℤ] ℤ where
  toFun p := coeff i 0*p 0 + coeff i 1*p 1 + coeff i 2*p 2 + coeff i 3*p 3
  map_add' p q := by simp; ring
  map_smul' a p := by simp; ring

def R₁ (p : X) := 2*p 0 + 4*p 1 + p 2 - p 3
def R₂ (p : X) := p 0 + 2*p 1 + p 2
def R₃ (p : X) := p 0 + p 1
def R₄ (p : X) := 2*p 0 + 3*p 1 + p 2 - p 3

set_option maxHeartbeats 2000000

lemma signs :
    (∀ i, g i (v i) = 0) ∧ (∀ i j, i ≠ j → 0 < g i (v j)) ∧
    (∀ i w, 0 < g i (q w)) := by decide

lemma box : ∀ (a b : Fin 3) (c : Fin 6) (u : Fin 3),
    let p : X := ![a.val,b.val+1,c.val+1,u.val]
    R₃ p ≤ 3 → (∀ i, 0 < g i p) →
    p = q 0 ∨ p = q 1 ∨ (R₃ p = 3 ∧ 7 ≤ R₂ p ∧ 9 < R₄ p) := by decide

lemma bounds (p : X) (h : ∀ i, 0 < g i p) :
    7 * R₃ p < 4 * R₂ p ∧ 9 * R₃ p < 4 * R₄ p ∧
    0 < 5*p 0 + p 1 ∧ 0 < p 1 ∧ 0 < p 2 ∧
    3*p 2 < 7*R₃ p ∧ 0 < R₃ p + 4*p 3 ∧ p 3 < R₃ p := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  norm_num [g,coeff,R₃,R₂,R₄] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h0,h4,h8,h12]
  · linarith only [h0,h6,h10,h12]
  · linarith only [h5,h6,h7,h10]
  · linarith only [h0,h2,h3,h8]
  · linarith only [h1,h4,h11]
  · linarith only [h0,h3,h7,h10]
  · linarith only [h1,h5,h10]
  · linarith only [h2,h7,h9]


lemma exclude (b c : ℤ) (hb : 0 < b) (hc : 0 < c)
    (p : X) (h : ∀ i, 0 < g i p)
    (cost : b*R₂ p + c*R₃ p + R₄ p ≤ 7*b + 3*c + 9) :
    ∃ w, p = q w := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := bounds p h
  have sm : R₃ p ≤ 3 := by
    by_contra e
    have t : 7 ≤ R₂ p := by omega
    have u : 9 < R₄ p := by omega
    have d : 3 ≤ R₃ p := by omega
    linarith only [cost,u,mul_le_mul_of_nonneg_left t hb.le,mul_le_mul_of_nonneg_left d hc.le]
  unfold R₃ at sm a6 a7 a8
  let x : Fin 3 := ⟨(p 0).toNat,by omega⟩
  let y : Fin 3 := ⟨(p 1-1).toNat,by omega⟩
  let z : Fin 6 := ⟨(p 2-1).toNat,by omega⟩
  let u : Fin 3 := ⟨(p 3).toNat,by omega⟩
  have eq : (![x.val,y.val+1,z.val+1,u.val] : X) = p := by
    funext i
    fin_cases i <;> simp [x,y,z,u] <;> omega
  have all := box x y z u
  dsimp only at all
  rw [eq] at all
  rcases all sm h with e|e|⟨s,r,t⟩
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩
  rw [s] at cost
  linarith only [cost,t,mul_le_mul_of_nonneg_left r hb.le]

variable (b c : ℤ)
def P (p : X) : X :=
  ![R₃ p,R₂ p,R₁ p,(b-1)*R₂ p + (c-1)*R₃ p - p 1]

def second (y : X) : ℤ := (b-1)*y 1 + (c-1)*y 0 - y 3

def back : X →ₗ[ℤ] X where
  toFun y := ![y 0 - second b c y,second b c y,y 1 - y 0 - second b c y,
    y 0 + y 1 + second b c y - y 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [second] <;> ring
  map_smul' d x := by
    funext i
    fin_cases i <;> simp [second] <;> ring

lemma inverse (p : X) : back b c (P b c p) = p := by
  funext i
  fin_cases i <;> simp [back,P,second,R₁,R₂,R₃] <;> ring

lemma direct (p : X) : P b c (back b c p) = p := by
  funext i
  fin_cases i <;> simp [P,back,second,R₁,R₂,R₃] <;> ring

lemma total (p : X) : (∑ i, P b c p i) = b*R₂ p + c*R₃ p + R₄ p := by
  simp [P,R₁,R₂,R₃,R₄,Fin.sum_univ_succ]
  ring

lemma rank : LinearIndependent ℝ (fun w i => (P b c (q w) i : ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  have A := congrFun h 0
  have B := congrFun h 2
  norm_num [Fin.sum_univ_succ,P,q,R₁,R₃] at A B
  intro i
  fin_cases i <;> norm_num <;> linarith

lemma choose (T : ℤ) (k : ℕ) (time : 9*((4:ℤ)+k)+21 ≤ T) :
    ∃ b c : ℤ, 0 < b ∧ (k:ℤ)+2 < c ∧ 7*b + 3*c + 9 = T := by
  by_cases e : T%3 = 1
  · exact ⟨1,(T-16)/3,by omega⟩
  by_cases f : T%3 = 2
  · exact ⟨2,(T-23)/3,by omega⟩
  exact ⟨3,(T-30)/3,by omega⟩


lemma regular (k : ℕ) (hb : 0 < b) (hc : (k:ℤ)+2 < c) (p : X)
    (cond : 0 < R₁ p ∧ 0 < R₂ p ∧ 0 < R₃ p ∧ p 1 ≤ R₃ p) :
    (∀ i, 0 < P b c p i) ∧ (k:ℤ)*P b c p 0 < P b c p 3 := by
  obtain ⟨h1,h2,h3,h4⟩ := cond
  have kpos : 0 ≤ (k:ℤ) := by omega
  have base : 0 ≤ (k:ℤ)*R₃ p := mul_nonneg kpos h3.le
  have gap : (k:ℤ)*R₃ p < (b-1)*R₂ p + (c-1)*R₃ p - p 1 := by
    have lhs := mul_nonneg (show 0 ≤ b-1 by omega) h2.le
    have rhs := mul_pos (show 0 < c-2-k by omega) h3
    linarith
  refine ⟨?_,gap⟩
  intro i
  fin_cases i
  · exact h3
  · exact h2
  · exact h1
  · exact lt_of_le_of_lt base gap

lemma points :
    (∀ i, 0 < R₁ (v i) ∧ 0 < R₂ (v i) ∧ 0 < R₃ (v i) ∧ v i 1 ≤ R₃ (v i)) ∧
    (∀ i, 0 < R₁ (q i) ∧ 0 < R₂ (q i) ∧ 0 < R₃ (q i) ∧ q i 1 ≤ R₃ (q i)) := by decide

lemma costs (hb : 0 < b) (hc : 0 < c) :
    (∀ i, (∑ j, P b c (v i) j) < 7*b+3*c+9) ∧
    (∀ w, (∑ j, P b c (q w) j) = 7*b+3*c+9) := by
  constructor
  · intro i
    rw [total]
    fin_cases i <;> norm_num [v,R₂,R₃,R₄] <;> omega
  · intro w
    rw [total]
    fin_cases w <;> norm_num [q,R₂,R₃,R₄] <;> ring

end SliceTwo

open SliceTwo

/-- The 4-dimensional slice with two independent first winners and thirteen rivals. -/
public theorem seed_two (T : ℤ) (k : ℕ) (time : 9*((4:ℤ)+k)+21 ≤ T) :
    Layer T 4 13 2 k := by
  obtain ⟨b,c,hb,gap,eq⟩ := SliceTwo.choose T k time
  have hc : 0 < c := by omega
  let F := SliceTwo.P b c
  let G := fun i => (SliceTwo.g i).comp (SliceTwo.back b c)
  have eval (i p) : G i (F p) = SliceTwo.g i p := by
    simp only [G,F,LinearMap.comp_apply,SliceTwo.inverse]
  have cp i := regular b c k hb gap (v i) (points.1 i)
  have wp i := regular b c k hb gap (q i) (points.2 i)
  obtain ⟨cv,cq⟩ := costs b c hb hc
  refine ⟨Fin 4,Fin 13,Fin 2,inferInstance,inferInstance,inferInstance,0,3,G,
    fun i => F (v i),fun w => F (q w),by simp,by simp,by simp,by decide,
    fun i => (cp i).1,fun w => (wp w).1,fun i => (cp i).2,fun w => (wp w).2,
    fun i => (cv i).trans_eq eq,fun w => (cq w).trans eq,
    fun i => (eval _ _).trans (signs.1 i),fun i j e => (signs.2.1 i j e).trans_eq (eval _ _).symm,
    fun i w => (signs.2.2 i w).trans_eq (eval _ _).symm,?_,SliceTwo.rank b c⟩
  intro p cost strict
  have bill := SliceTwo.total b c (SliceTwo.back b c p)
  rw [SliceTwo.direct] at bill
  obtain ⟨w,rep⟩ := SliceTwo.exclude b c hb hc (SliceTwo.back b c p) strict (by omega)
  exact ⟨w,(SliceTwo.direct b c p).symm.trans (congrArg F rep)⟩

#print axioms seed_two

end Graviterra.Extension

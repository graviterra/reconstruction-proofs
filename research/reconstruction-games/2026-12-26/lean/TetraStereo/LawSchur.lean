module
public import TetraStereo.LawCore
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Graviterra · Prescribed laws in aggregate and difference coordinates. -/
@[expose] public noncomputable section
open Finset Module Graviterra.Absorption
open scoped Classical IntermediateField
namespace Graviterra.Laws
variable {I : Type} [Fintype I] {α : ℝ} {Q : I → I → ℚ} {D : Option I → Option I → ℚ}

variable {x y : Option I → ℝ}

def coeff (G : I → ℚ) (v : Option I → ℝ) := ∑ i, (G i : ℝ) * agg v i

def output (D : Option I → Option I → ℚ) (i : I) := D (some i) none / D none none

def base (D : Option I → Option I → ℚ) (i j : I) :=
  D (some i) (some j) - D none none * output D i * output (tr D) j

def assemble (E : I → I → ℚ) (F G : I → ℚ) (l : ℚ) (i j : Option I) :=
  extQ E i j + l * augment F 1 i * augment G 1 j

omit [Fintype I] in
theorem exact_form (h : D none none ≠ 0) :
    D = assemble (base D) (output D) (output (tr D)) (D none none) := by
  ext i j
  cases i <;> cases j <;> simp [assemble,augment,extQ,base,output,tr] <;> field_simp

omit [Fintype I] in
theorem assemble_tr (E : I → I → ℚ) (F G : I → ℚ) (l : ℚ) :
    tr (assemble E F G l) = assemble (tr E) G F l := by
  ext i j
  simp only [tr,assemble]
  rw [show extQ E j i = extQ (tr E) i j from congrFun (congrFun (tr_ext E) i) j]
  ring

theorem split_iff {l : ℚ} (hl : l ≠ 0) (E : I → I → ℚ) (F G : I → ℚ) :
    whole α (assemble E F G l) (extQ Q) y ↔
      whole α E Q (agg y) ∧ coeff G y = -y none := by
  have e (i : Option I) :
      linQ (assemble E F G l) y i =
        linQ (extQ E) y i + (l:ℝ) * ((augment F 1 i : ℚ) : ℝ) * (y none + coeff G y) := by
    unfold linQ assemble coeff
    simp only [Rat.cast_add,Rat.cast_mul,add_mul,sum_add_distrib]
    congr 1
    rw [Fintype.sum_option]
    simp only [augment,agg,Rat.cast_one,mul_one,mul_assoc,mul_add,mul_sum]
  have s : whole α (assemble E F G l) (extQ Q) y → coeff G y = -y none := by
    intro h
    have t := h none
    rw [e,lin_ext,lin_ext] at t
    simp [augment,hl] at t
    linarith
  constructor
  · intro h
    refine ⟨fun i => ?_,s h⟩
    have t := h (some i)
    rw [e,lin_ext,lin_ext,s h] at t
    simpa [augment] using t
  · rintro ⟨h,t⟩ i
    rw [e,lin_ext,lin_ext,t]
    cases i <;> simp [augment,h _]

theorem corner (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (hr : whole α D (extQ Q) y) (hl : whole α (tr D) (extQ (tr Q)) x)
    (he : pair (extQ Q) x y ≠ 0) (hs : Single α D (extQ Q) y) : D none none ≠ 0 := by
  have hi := full hd hl (by exact hr : whole α (tr (tr D)) (extQ (tr (tr Q))) y)
    (by rw [← tr_ext];exact fun e => he ((swap_linQ x (extQ Q) y).trans e))
  intro hz
  have eq := hl none
  rw [lin_ext] at eq
  simp [linQ,Fintype.sum_option,tr,hz,augment] at eq
  have e := Fintype.linearIndependent_iff.mp hi (fun i => D (some i) none)
    (by simpa [agg,Algebra.smul_def] using eq)
  let v := augment (fun _ : I => (0:ℝ)) 1
  have hv : whole α D (extQ Q) v := by
    intro i
    rw [lin_ext]
    cases i <;> simp [linQ,v,Fintype.sum_option,augment,agg,e,hz]
  obtain ⟨c,hc⟩ := hs v hv
  have h (i : I) : c * agg y i = 0 := (congrFun hc (some i)).symm
  have h0 : c ≠ 0 := by
    intro e'
    have u := congrFun hc none
    simp [v,augment,e'] at u
  have h1 : agg y = 0 := funext fun i => (mul_eq_zero.mp (h i)).resolve_left h0
  rw [pair_ext,h1] at he
  simp [pair,linQ] at he

theorem simple (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (hr : whole α D (extQ Q) y) (hl : whole α (tr D) (extQ (tr Q)) x)
    (he : pair (extQ Q) x y ≠ 0) (hn : D none none ≠ 0) : Single α D (extQ Q) y := by
  intro v h
  obtain ⟨c,hc⟩ := unique_aggregate hd hr hl he v h
  have L (z : Option I → ℝ) (hz : whole α D (extQ Q) z) :
      coeff (output (tr D)) z = -z none := by
    rw [exact_form hn] at hz
    exact ((split_iff hn _ _ _).mp hz).2
  refine ⟨c,?_⟩
  ext i
  cases i with
  | some i => exact congrFun hc i
  | none =>
    have e : coeff (output (tr D)) v = c * coeff (output (tr D)) y := by
      simp only [coeff,hc,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm c]
    rw [L _ h,L _ hr] at e
    change v none = c * y none
    linarith
end Graviterra.Laws


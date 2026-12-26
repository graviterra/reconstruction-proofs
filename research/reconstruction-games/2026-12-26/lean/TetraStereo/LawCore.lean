module
public import TetraStereo.GameCost
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Graviterra · Prescribed laws in aggregate and difference coordinates. -/
@[expose] public noncomputable section
open Finset Module Graviterra.Absorption
open scoped Classical IntermediateField
namespace Graviterra.Laws
variable {I : Type} [Fintype I] {α : ℝ} {Q : I → I → ℚ} {D : Option I → Option I → ℚ}

def tr {J : Type} (A : J → J → ℚ) (i j : J) := A j i

def extQ (Q : I → I → ℚ) (i j : Option I) : ℚ :=
  match i,j with
  | some a,some b => Q a b
  | _,_ => 0

def augment {K : Type} (x : I → K) (t : K) : Option I → K
  | none => t
  | some i => x i

def whole {J : Type} [Fintype J] (α : ℝ) (A Q : J → J → ℚ) (v : J → ℝ) :=
  ∀ i, linQ A v i = α * linQ Q v i

def pair {J : Type} [Fintype J] (Q : J → J → ℚ) (x y : J → ℝ) := ∑ i, x i * linQ Q y i

def Single {J : Type} [Fintype J] (α : ℝ) (A Q : J → J → ℚ) (y : J → ℝ) :=
  ∀ v, whole α A Q v → ∃ c : ℝ, v = c • y

def agg (v : Option I → ℝ) (i : I) := v (some i)

theorem lin_ext (Q : I → I → ℚ) (v : Option I → ℝ) :
    linQ (extQ Q) v = augment (linQ Q (agg v)) 0 := by
  ext i
  cases i <;> simp [linQ,extQ,Fintype.sum_option,augment,agg]

theorem pair_ext (Q : I → I → ℚ) (x y : Option I → ℝ) :
    pair (extQ Q) x y = pair Q (agg x) (agg y) := by
  simp [pair,lin_ext,Fintype.sum_option,augment,agg]

omit [Fintype I] in
theorem tr_ext (Q : I → I → ℚ) : tr (extQ Q) = extQ (tr Q) := by
  ext i j;cases i <;> cases j <;> rfl

theorem full (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    {x y : Option I → ℝ} (hr : whole α D (extQ Q) y)
    (hl : whole α (tr D) (extQ (tr Q)) x) (he : pair (extQ Q) x y ≠ 0) :
    LinearIndependent ℚ (agg y) := by
  rw [← tr_ext] at hl
  let V := Submodule.span ℚ (Set.range (agg y))
  let := Module.Finite.span_of_finite ℚ (Set.finite_range (agg y))
  have h := pencil_degree α D (extQ Q) x y hr hl he V (by
    intro i
    rw [lin_ext]
    cases i with
    | none => exact V.zero_mem
    | some i =>
      refine Submodule.sum_mem _ fun j _ => ?_
      simpa [Algebra.smul_def] using V.smul_mem (Q i j)
        (Submodule.subset_span (Set.mem_range_self (f := agg y) j)))
  rw [linearIndependent_iff_card_le_finrank_span,← hd]
  exact h.2

theorem unique_aggregate (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    {x y : Option I → ℝ} (hr : whole α D (extQ Q) y)
    (hl : whole α (tr D) (extQ (tr Q)) x) (he : pair (extQ Q) x y ≠ 0)
    (z : Option I → ℝ) (hz : whole α D (extQ Q) z) :
    ∃ c : ℝ, agg z = c • agg y := by
  let m := fun v => pair (extQ Q) x v
  refine ⟨m z / m y,?_⟩
  ext i
  let v := fun k => agg y i * z k - agg z i * y k
  have e (B : Option I → Option I → ℚ) (k) :
      linQ B v k = agg y i * linQ B z k - agg z i * linQ B y k := by
    simp only [v,linQ,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hv : whole α D (extQ Q) v := by
    intro j; rw [e,e,hz,hr];ring
  have h : m v = 0 := by
    by_contra hn
    exact (full hd hv hl hn).ne_zero i (by change v (some i) = 0;unfold v agg;ring)
  have h' : m v = agg y i * m z - agg z i * m y := by
    unfold m pair
    simp only [e,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change agg z i = _ * _
  rw [div_mul_eq_mul_div,eq_div_iff (show m y ≠ 0 from he)]
  linarith

theorem no_coordinate (u : I → ℝ) (hu : LinearIndependent ℚ u)
    (hs : ∑ i, u i = 1) (hn : 2 ≤ Fintype.card I) (i : I) : Irrational (u i) := by
  rintro ⟨q,hq⟩
  let f (j : I) : ℚ := (if j = i then 1 else 0) - q
  have hf : ∑ j, f j • u j = 0 := by
    simp [f,Algebra.smul_def,sub_mul,sum_sub_distrib,← mul_sum,hs,hq,apply_ite Rat.cast,ite_mul]
  have hz := Fintype.linearIndependent_iff.mp hu f hf
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hj' := hz j
  simp [f,hj] at hj'
  simpa [f,hj'] using hz i

end Graviterra.Laws


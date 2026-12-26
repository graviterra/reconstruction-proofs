module
public import TetraStereo.LawField
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Graviterra · Prescribed laws in aggregate and difference coordinates. -/
@[expose] public noncomputable section
open Finset Module Graviterra.Absorption
open scoped Classical IntermediateField
namespace Graviterra.Laws
variable {I : Type} [Fintype I] {α : ℝ} {Q : I → I → ℚ} {D : Option I → Option I → ℚ}

variable [DecidableEq I] {x y : Option I → ℝ}

def FieldLaw (α : ℝ) (x : Option I → ℝ) :=
  LinearIndependent ℚ (agg x) ∧
  Submodule.span ℚ (Set.range (agg x)) = ℚ⟮α⟯.toSubalgebra.toSubmodule ∧ x none ∈ ℚ⟮α⟯

def Supported (α : ℝ) (a : I) (D : Option I → Option I → ℚ) (x y : Option I → ℝ) :=
  (∀ j, j ≠ a → D (some j) (some j) = 0) ∧
  whole α D (extQ (coarse a)) y ∧ whole α (tr D) (extQ (coarse a)) x ∧
  Single α D (extQ (coarse a)) y

def Tests (α : ℝ) (a : I) (x y : Option I → ℝ)
    (E : I → I → ℚ) (F G : I → ℚ) (l : ℚ) :=
  l ≠ 0 ∧ whole α E (coarse a) (agg y) ∧ whole α (tr E) (coarse a) (agg x) ∧
  coeff F x = -x none ∧ coeff G y = -y none ∧
  ∀ j, j ≠ a → E j j + l * F j * G j = 0

omit [DecidableEq I] in
theorem tests_unique {E E' : I → I → ℚ} (h : LinearIndependent ℚ (agg y))
    (he : whole α E Q (agg y)) (he' : whole α E' Q (agg y)) : E = E' := by
  ext i j
  have e := (he i).trans (he' i).symm
  have f := Fintype.linearIndependent_iff.mp h (fun k => E i k - E' i k)
    (by simpa [Algebra.smul_def,sub_mul,sum_sub_distrib,linQ,sub_eq_zero] using e)
  exact sub_eq_zero.mp (f j)

omit [DecidableEq I] in
theorem coeff_unique {G G' : I → ℚ} (h : LinearIndependent ℚ (agg y))
    (he : coeff G y = coeff G' y) : G = G' := by
  ext j
  have f := Fintype.linearIndependent_iff.mp h (fun k => G k - G' k)
    (by simpa [Algebra.smul_def,sub_mul,sum_sub_distrib,coeff,sub_eq_zero] using he)
  exact sub_eq_zero.mp (f j)

theorem field_coord (a : I) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (hs : ∑ i, agg x i = 1) (hi : LinearIndependent ℚ (agg x))
    (E : I → I → ℚ) (F : I → ℚ) (he : whole α E (coarse a) (agg x))
    (hf : coeff F x = -x none) : FieldLaw α x := by
  have hK := field_span a (agg x) hs h hd E he
  refine ⟨hi,hK,?_⟩
  have hn : -x none ∈ Submodule.span ℚ (Set.range (agg x)) := by
    rw [← hf]
    refine Submodule.sum_mem _ fun j _ => ?_
    simpa [Algebra.smul_def] using (Submodule.span ℚ (Set.range (agg x))).smul_mem (F j)
      (Submodule.subset_span (Set.mem_range_self (f := agg x) j))
  rw [hK] at hn
  change -x none ∈ ℚ⟮α⟯ at hn
  simpa using (ℚ⟮α⟯.neg_mem hn)

theorem prescribed_laws (a : I) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (hx : ∑ i, agg x i = 1) (hy : ∑ i, agg y i = 1)
    (hne : pair (extQ (coarse a)) x y ≠ 0) :
    Supported α a D x y ↔ FieldLaw α x ∧ FieldLaw α y ∧
      ∃ E F G l, Tests α a x y E F G l ∧ D = assemble E F G l := by
  constructor
  · rintro ⟨h0,hr,hl,hs⟩
    have hu : whole α (tr D) (extQ (tr (coarse a))) x := by rw [coarse_trans];exact hl
    have hn := corner hd hr hu hne hs
    have iy := full hd hr hu hne
    have ix := full hd hu (by exact hr : whole α (tr (tr D)) (extQ (tr (tr (coarse a)))) y)
      (by rw [← tr_ext];exact fun e => hne ((swap_linQ x _ y).trans e))
    have eq := exact_form hn
    rw [eq] at hr
    rw [eq,assemble_tr] at hl
    obtain ⟨er,gr⟩ := (split_iff hn _ _ _).mp hr
    obtain ⟨el,fl⟩ := (split_iff hn _ _ _).mp hl
    refine ⟨field_coord a h hd hx ix _ _ el fl,field_coord a h hd hy iy _ _ er gr,
      _,_,_,_,⟨hn,er,el,fl,gr,?_⟩,eq⟩
    intro j hj
    have he := h0 j hj
    rw [eq] at he
    exact he
  · rintro ⟨_,_,E,F,G,l,⟨hn,er,el,fl,gr,h0⟩,rfl⟩
    have hr := (split_iff (Q := coarse a) hn E F G).mpr ⟨er,gr⟩
    have hl : whole α (tr (assemble E F G l)) (extQ (coarse a)) x := by
      rw [assemble_tr]
      exact (split_iff hn _ _ _).mpr ⟨el,fl⟩
    exact ⟨h0,hr,hl,simple hd hr (by rw [coarse_trans];exact hl)
      hne (by simpa [assemble,extQ,augment] using hn)⟩
end Graviterra.Laws


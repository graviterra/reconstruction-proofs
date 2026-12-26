module
public import TetraStereo.LawPhysical
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Graviterra · Prescribed laws in aggregate and difference coordinates. -/
@[expose] public noncomputable section
open Finset Module Graviterra.Absorption
open scoped Classical IntermediateField
namespace Graviterra.Laws
variable {I : Type} [Fintype I] {α : ℝ} {Q : I → I → ℚ} {D : Option I → Option I → ℚ}

variable [DecidableEq I]

omit [Fintype I] in
theorem pack_scale (a : I) (t : ℝ) (x : Option I → ℝ) : pack a (t • x) = t • pack a x := by
  ext i; cases i <;> simp only [pack,Pi.smul_apply,smul_eq_mul] <;> (try split_ifs) <;> ring

theorem single_pack (a : I) (y : Option I → ℝ) :
    Single α (transform a D) (extQ (coarse a)) (pack a y) ↔ Single α D (physical a) y := by
  constructor
  · intro h v hv
    obtain ⟨c,hc⟩ := h _ ((physical_whole a v).mpr hv)
    exact ⟨c,(pack_equiv a).1 (hc.trans (pack_scale _ _ _).symm)⟩
  · intro h v hv
    obtain ⟨u,rfl⟩ := (pack_equiv a).2 v
    obtain ⟨c,rfl⟩ := h _ ((physical_whole a u).mp hv)
    exact ⟨c,pack_scale _ _ _⟩

theorem physical_support (a : I) (x y : Option I → ℝ) :
    Supported α a (transform a D) (pack a x) (pack a y) ↔
    (∀ j, j ≠ a → D (some j) (some j) = 0) ∧
    whole α D (physical a) y ∧ whole α (tr D) (physical a) x ∧ Single α D (physical a) y := by
  rw [Supported,physical_whole,transform_tr,physical_whole,single_pack]
  have h (j) (hj : j ≠ a) : transform a D (some j) (some j) = D (some j) (some j) :=
    by simp [transform,pull,hj]
  exact and_congr_left' (forall_congr' fun j => forall_congr' fun hj => by rw [h j hj])

omit [Fintype I] in
theorem aggregate_pos (a : I) {x : Option I → ℝ} (hx : ∀ i, 0 < x i) (i : I) :
    0 < agg (pack a x) i := by
  by_cases e : i=a <;> simp [agg,pack,e,hx,add_pos (hx _) (hx _)]

theorem recognition (a : I) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (x y : Option I → ℝ) (hx : ∑ i,x i = 1) (hy : ∑ i,y i = 1)
    (hx' : ∀ i, 0 < x i) (hy' : ∀ i, 0 < y i) :
    ((∀ j, j ≠ a → D (some j) (some j) = 0) ∧
      whole α D (physical a) y ∧ whole α (tr D) (physical a) x ∧
      Single α D (physical a) y) ↔
      FieldLaw α (pack a x) ∧ FieldLaw α (pack a y) ∧
      ∃ E F G l, Tests α a (pack a x) (pack a y) E F G l ∧
        transform a D = assemble E F G l := by
  rw [← physical_support]
  refine prescribed_laws a h hd ((pack_sum _ _).trans hx) ((pack_sum _ _).trans hy) ?_
  rw [pair_ext]
  let : Nonempty I := ⟨a⟩
  apply ne_of_gt
  refine sum_pos (fun i _ => mul_pos (aggregate_pos a hx' i) ?_) univ_nonempty
  refine sum_pos' (fun j _ => mul_nonneg ?_ (aggregate_pos a hy' j).le) ⟨a,mem_univ _,?_⟩
  · unfold coarse;split <;> simp
  · simpa [coarse] using aggregate_pos a hy' a

omit [Fintype I] in
theorem mixed_difference (a : I) :
    transform a D none none =
      D none none - D none (some a) - D (some a) none + D (some a) (some a) := by
  simp [transform,pull];ring

end Graviterra.Laws


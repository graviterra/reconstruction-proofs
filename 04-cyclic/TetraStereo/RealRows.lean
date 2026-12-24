module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Convex.Extreme

/-!
# Graviterra · Sparse dual representations for arbitrary real halfspaces
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.LinearBound
open Finset Module Filter
open scoped Classical
variable {K D : Type} [Fintype K] [Fintype D]

def dot (a x : D → ℝ) := ∑ j, a j * x j

def U (a : K → D → ℝ) : (K → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun y := ∑ w, y w • a w
  map_add' y z := by simp [add_smul,sum_add_distrib]
  map_smul' r y := by simp [mul_smul,smul_sum]

lemma eval_U (a : K → D → ℝ) (y : K → ℝ) (x : D → ℝ) :
    ∑ j, U a y j * x j = ∑ w, y w * dot (a w) x := by
  simp only [U,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,dot,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem sparse_rank (a : K → D → ℝ) (G : K → ℝ) (x c : D → ℝ)
    (hx : ∀ u : D → ℝ, (∀ i, dot (a i) x = G i → dot (a i) u = 0) → u = 0) :
    ∃ y : K → ℝ, U a y = c ∧ (univ.filter (fun w => y w ≠ 0)).card ≤ Fintype.card D ∧
      ∀ w, y w ≠ 0 → dot (a w) x = G w := by
  let T : Set K := {w | dot (a w) x = G w}
  let W := Submodule.span ℝ (a '' T)
  let e := dotProductEquiv ℝ D
  have bot : (W.map e.toLinearMap).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    apply hx
    intro i hi
    unfold W at hu
    rw [Submodule.map_span] at hu
    change u ∈ ((Submodule.span ℝ (e.toLinearMap '' (a '' T))).dualCoannihilator : Set (D → ℝ)) at hu
    rw [Submodule.coe_dualCoannihilator_span] at hu
    exact hu _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  have full : W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (W.map e.toLinearMap)
    rw [bot,finrank_bot,add_zero,e.finrank_map_eq] at h
    exact h
  obtain ⟨B,inc,_,sp,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ a) (Set.empty_subset T)
  let S := B.toFinset
  have cap : S.card ≤ Fintype.card D := by
    have n := LinearIndependent.fintype_card_le_finrank ind
    rw [finrank_pi] at n
    simpa only [S,Set.toFinset_card] using n
  have mem : c ∈ Submodule.span ℝ (a '' (S : Set K)) := by
    have sub : W ≤ Submodule.span ℝ (a '' B) := Submodule.span_le.mpr sp
    rw [full] at sub
    simp only [S,Set.coe_toFinset]
    exact sub Submodule.mem_top
  obtain ⟨b,eq⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp mem
  let y w := if w ∈ S then b w else 0
  have support (w) (ne : y w ≠ 0) : w ∈ S := by
    by_contra h
    exact ne (ite_eq_right h)
  refine ⟨y,?_,?_,fun w ne => inc (Set.mem_toFinset.mp (support w ne))⟩
  · change (∑ w, y w • a w) = c
    calc
      _ = ∑ w ∈ S, y w • a w := (sum_subset (subset_univ S) (by
        intro w _ h; simp [y,h])).symm
      _ = _ := (sum_congr rfl (fun w hw => by simp [y,hw])).trans eq
  exact (card_le_card (fun w hw => support w (mem_filter.mp hw).2)).trans cap

private lemma eventually_strict {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * a + b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (-b / a)
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := (div_lt_iff₀ ha).mp (hm.trans_le (Nat.cast_le.mpr hn))
  linarith

/-- If the active normals fail to span, perturbing in both directions
of their common nullspace contradicts extremality. -/
theorem sparse (a : K → D → ℝ) (G : K → ℝ) (x c : D → ℝ)
    (hx : x ∈ ({y : D → ℝ | ∀ w, dot (a w) y ≤ G w} : Set _).extremePoints ℝ) :
    ∃ y : K → ℝ, U a y = c ∧ (univ.filter (fun w => y w ≠ 0)).card ≤ Fintype.card D ∧
      ∀ w, y w ≠ 0 → dot (a w) x = G w := by
  apply sparse_rank
  intro u hu
  let y (z : D → ℝ) (n : ℕ) := fun j => x j + (n:ℝ)⁻¹ * z j
  have good (z : D → ℝ) (hz : ∀ w, dot (a w) x = G w → dot (a w) z = 0) :
      ∀ᶠ n : ℕ in atTop, ∀ p, dot (a p) (y z n) ≤ G p := by
    apply eventually_all.mpr
    intro p
    have eq (n : ℕ) : dot (a p) (y z n) = dot (a p) x + (n:ℝ)⁻¹ * dot (a p) z := by
      simp only [dot,y,mul_add,sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rcases (hx.1 p).eq_or_lt with h|h
    · exact Eventually.of_forall fun n => by rw [eq,h,hz p h];simp
    filter_upwards [eventually_ge_atTop 1,eventually_strict (sub_pos.mpr h) (-dot (a p) z)] with n hn l
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [eq]
    field_simp
    linarith
  have neg (w) (hw : dot (a w) x = G w) : dot (a w) (-u) = 0 := by
    simpa [dot,sum_neg_distrib] using hu w hw
  obtain ⟨n,⟨left,right⟩,n1⟩ :=
    (((good u hu).and (good (-u) neg)).and (eventually_ge_atTop 1)).exists
  have np : (0:ℝ) < n := by exact_mod_cast n1
  have e : y u n = x := by
    apply hx.2 (x₁ := y u n) left (x₂ := y (-u) n) right
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext j
    simp only [y,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,smul_eq_mul]
    ring
  ext j
  have ee := congrFun e j
  simp only [y,add_eq_left,mul_eq_zero,inv_eq_zero,np.ne',false_or] at ee
  exact ee

#print axioms eval_U
#print axioms sparse_rank
#print axioms sparse
end Graviterra.LinearBound
end

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Basic
import TetraStereo.Replication.Bounds
import Mathlib.Tactic.Linarith

/-!
# Sharp halfspace thresholds for simplex faces

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The lower bound holds for arbitrary lists of points in a real vector
space. For sharpness we use the standard simplex on the expanded
column set. Its face barycenters are uniform coordinate vectors.
-/

noncomputable section
namespace Graviterra.Delay
open Finset Replication.GraphMargin

private theorem vertex_threshold {I W : Type*} [Fintype I] [Fintype W]
    (h : ℕ) (hh : 2 ≤ h) (g : I → W → ℝ) (win : ∀ i, 0 < ∑ w, g i w)
    (block : ∀ i j, i ≠ j → ∀ U : Finset W, U.card ≤ h →
      (∑ w ∈ U, g i w) ≤ 0 ∨ (∑ w ∈ U, g j w) ≤ 0) :
    (∑ k ∈ range (Fintype.card I), h^k) ≤ Fintype.card W := by
  classical
  let G := constantGraph I (h-1)
  have base (i j : I) (ne : i ≠ j) : G.q i j = h - 1 := constantGraph_edge _ _ _ ne
  have single (i j : I) (w : W) (a : 0 < g i w) (b : 0 < g j w) : i = j := by
    by_contra ne
    have bad := block i j ne {w} (by simpa using (show 1 ≤ h by omega))
    simp [a.not_ge,b.not_ge] at bad
  obtain ⟨d,_,bound,edge⟩ := activation G.q G.diag G.symm g single win
    (fun i j ne U size => block i j ne U (by rw [base i j ne] at size; omega))
  obtain ⟨R,hr⟩ := SplitFlow.direct G d (by
    intro i j pos
    unfold SplitFlow.Can
    rw [G.symm j i]
    exact edge i j pos)
  obtain ⟨r,rise⟩ := SplitFlow.rank hr
  obtain ⟨f,rev,_⟩ := reverse_cost G r
  have arrow (i j : I) (a : R i j) : f j < f i ∧ SplitFlow.Can G d i j :=
    ⟨(rev _ _).mpr (rise i j a),(hr.1 i j a).2.1⟩
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have pos : 0 < G.q i j := by rw [base i j ne]; omega
    rcases hr.2 _ _ pos with a|a
    · exact (arrow _ _ a).1.ne' eq
    · exact (arrow _ _ a).1.ne eq
  have main := SplitFlow.potential (G := G) (H := G) f
    (fun i j pos => (hr.2 i j pos).imp (arrow i j) (arrow j i)) (fun _ _ => le_rfl)
    (fun i j e _ => SplitFlow.rise_uniform G (h-1) base f i j e)
  rw [uniform_sum G _ base f inj,show h-1+1 = h by omega] at main
  omega

private theorem bary {W V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : W → V) (φ : V →ₗ[ℝ] ℝ) (c : ℝ) (U : Finset W) (hu : U.Nonempty) :
    c < φ ((U.card:ℝ)⁻¹ • ∑ w ∈ U, v w) ↔ 0 < ∑ w ∈ U, (φ (v w) - c) := by
  rw [map_smul,map_sum,smul_eq_mul,lt_inv_mul_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hu)),
    sum_sub_distrib,sum_const,nsmul_eq_mul,sub_pos]

/-- The geometric lower bound. A face of a simplex is indexed by its
nonempty vertex subset. No independence hypothesis is needed. -/
public theorem halfspace_bound {I W V : Type*} [Fintype I] [Fintype W] [Nonempty W]
    [AddCommGroup V] [Module ℝ V]
    (h : ℕ) (hh : 2 ≤ h) (v : W → V) (φ : I → V →ₗ[ℝ] ℝ) (c : I → ℝ)
    (small : Fintype.card W < ∑ k ∈ range (Fintype.card I), h^k) :
    let center := fun U : Finset W => (U.card:ℝ)⁻¹ • ∑ w ∈ U, v w
    (∀ i, c i < φ i (center univ)) →
    ∃ U : Finset W, U.Nonempty ∧ U.card ≤ h ∧
      ∃ i j, i ≠ j ∧ c i < φ i (center U) ∧ c j < φ j (center U) := by
  intro center inside
  let g := fun i w => φ i (v w) - c i
  have win (i) : 0 < ∑ w, g i w := (bary v (φ i) (c i) univ univ_nonempty).mp (inside i)
  by_contra bad
  apply small.not_ge (vertex_threshold h hh g win ?_)
  intro i j ne U size
  by_contra! both
  have hn : U.Nonempty := by
    by_contra! hempty
    simp [hempty] at both
  exact bad ⟨U,hn,size,i,j,ne,(bary _ _ _ U hn).mpr both.1,(bary _ _ _ U hn).mpr both.2⟩

private theorem standard {W : Type*} [Fintype W] [DecidableEq W]
    (g : W → ℝ) (U : Finset W) (hu : U.Nonempty) :
    0 < ∑ w, g w * (if w ∈ U then (U.card:ℝ)⁻¹ else 0) ↔ 0 < ∑ w ∈ U, g w := by
  simp only [mul_ite,mul_zero]
  rw [←sum_filter,show univ.filter (· ∈ U) = U by ext; simp,← sum_mul]
  exact mul_pos_iff_of_pos_right (inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr hu)))

/-- Sharpness on the standard simplex. A halfspace on barycentric
coordinates y tests whether the dot product with its row is positive. -/
public theorem halfspace_sharp {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (h : ℕ) (hh : 2 ≤ h) :
    ∃ w : I → ℕ, ∃ g : I → (Σ i, Fin (w i)) → ℝ,
    let center := fun U : Finset (Σ i, Fin (w i)) => fun j =>
      if j ∈ U then (U.card:ℝ)⁻¹ else 0
    Fintype.card (Σ i, Fin (w i)) = (∑ k ∈ range (Fintype.card I), h^k) ∧
    (∀ i, 0 < ∑ j, g i j * center univ j) ∧
    ∀ U : Finset (Σ i, Fin (w i)), U.Nonempty → U.card ≤ h →
      ∀ i l, i ≠ l → (∑ j, g i j * center U j) ≤ 0 ∨ (∑ j, g l j * center U j) ≤ 0 := by
  let G := constantGraph I (h-1)
  let f := fun i => (Fintype.equivFin I i).val
  have hf : Function.Injective f := fun _ _ e => (Fintype.equivFin I).injective (Fin.ext e)
  let g := gains (ordered G f)
  have base (i j : I) (ne : i ≠ j) : G.q i j = h - 1 := constantGraph_edge _ _ _ ne
  have tot := unit_totals G f
  have dec : (fun a b : I => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq I) := Subsingleton.elim _ _
  rw [dec] at tot
  obtain ⟨leg,win,card⟩ := positions G g (legal_gains (order_form G f hf)) (paths G f)
    (fun i => zero_lt_one.trans_eq (tot i).symm)
  have ne : (univ : Finset (Σ i, Fin (paths G f i))).Nonempty := by
    by_contra! empty
    have pos := win (Classical.arbitrary I)
    rw [empty,sum_empty] at pos
    exact pos.ne rfl
  refine ⟨paths G f,fun i a => g i a.1,?_,fun i => (standard _ univ ne).mpr (win i),?_⟩
  · rw [card,uniform_sum G _ base f hf,show h-1+1 = h by omega]
  intro U hu size i l diff
  by_contra! both
  have b := prefix_block G _ leg i l diff U (by rw [base _ _ diff];omega)
  exact b.elim ((standard _ U hu).mp both.1).not_ge ((standard _ U hu).mp both.2).not_ge

end Graviterra.Delay

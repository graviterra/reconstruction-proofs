module
public import TetraStereo.AbsorbingCycle

/-! Graviterra • parity obstruction for sparse deterministic recursive absorption. -/
@[expose] public noncomputable section
open Module Matrix Finset Equiv
open scoped Classical
namespace Graviterra.Absorption.Game
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α : ℝ}

theorem full_degree_solver [Nonempty I] (H : G.Equalizers α)
    (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (u v : I ≃ J) (hne : ∀ i, u i ≠ v i) (hpair : ∀ i j, ¬G.loop i j ↔ j = u i ∨ j = v i) :
    ∀ z : I → ℚ, ∃ w : I → ℚ, ∀ i, w i + w ((v.trans u.symm) i) = z i := by
  have hr := degree_le_rank H
  rw [hd] at hr
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm G.incidence.rank_le_card_height hr)
  intro z
  obtain ⟨y,hy⟩ := hs z
  refine ⟨fun i => y (u i),fun i => ?_⟩
  have hQ (j) : G.incidence i j =
      (if j = u i then 1 else 0) + (if j = v i then 1 else 0) := by
    simp only [incidence,Matrix.of_apply,Q]
    have := hpair i j
    have := hne i
    split_ifs <;> norm_num <;> grind
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [←congrFun hy i]
  simp [Matrix.mulVec,dotProduct,hQ,add_mul,sum_add_distrib]

theorem paired_odd [Nonempty I] (ha : Irrational α) (H : G.Equalizers α)
    (hn : Fintype.card G.endings ≤ 2 * (minpoly ℚ α).natDegree) :
    ¬Even (minpoly ℚ α).natDegree := by
  have hi := two_per_row ha H
  have hj := two_per_row ha (swap H)
  rw [flip_endings] at hj
  obtain ⟨_,hi',hj'⟩ := equalizers_degree _ H
  have hd : (minpoly ℚ α).natDegree = Fintype.card I := by omega
  obtain ⟨u,v,hne,hpair⟩ := paired ha H (by omega) (by omega)
  rw [hd]
  exact fun he => cycle_contradiction _ (paired_cycle H hd u v hpair)
    he (full_degree_solver H hd u v hne hpair)

theorem even_absorbing_lower (ha : Irrational α) (H : G.Limit α)
    (he : Even (minpoly ℚ α).natDegree) :
    2 * (minpoly ℚ α).natDegree + 1 ≤ Fintype.card G.endings := by
  obtain ⟨p,q,_,_,hc⟩ := extract ha.ne_zero H
  by_contra! ht
  exact paired_odd ha hc ((restrict_endings G p q).trans (by omega)) he

/-- SMALL §8 (14) and the parity refinement, without an input equalizer hypothesis. -/
theorem sparse_absorption (ha : Irrational α) (H : G.Limit α) :
    (minpoly ℚ α).natDegree ≤ G.incidence.rank ∧
    2 * max 3 (minpoly ℚ α).natDegree ≤ Fintype.card G.endings ∧
    (Even (minpoly ℚ α).natDegree →
      2 * (minpoly ℚ α).natDegree + 1 ≤ Fintype.card G.endings) :=
  ⟨limit_rank ha.ne_zero H,absorbing_lower ha H,even_absorbing_lower ha H⟩

end Graviterra.Absorption.Game


module
public import TetraStereo.AbsorbingWeighted

/-! Graviterra • rank, support and signs for stochastic recursive games. -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Absorption.Weighted
variable {I J : Type} [Fintype I] [Fintype J] {G : Weighted I J} {α : ℝ}

def A (G : Weighted I J) (i : I) (j : J) := G.Q i j * G.reward i j

omit [Fintype I] [Fintype J] in
theorem gap_eq (G : Weighted I J) (i : I) (j : J) (α : ℝ) :
    G.gap α i j = (G.Q i j:ℝ) * ((G.reward i j:ℝ) - α) := by
  by_cases h : G.Q i j = 0 <;> simp [gap,loop,h]

omit [Fintype I] [Fintype J] in
theorem gap_lin (G : Weighted I J) (i : I) (j : J) (α : ℝ) :
    G.gap α i j = (G.A i j : ℝ) - α * G.Q i j := by
  rw [gap_eq,A,Rat.cast_mul];ring

theorem degree_le_rank [Nonempty I] (H : G.Equalizers α) :
    (minpoly ℚ α).natDegree ≤ G.Q.rank := by
  obtain ⟨x,y,hx,hy⟩ := H
  have hr (i : I) : linQ G.A y i = α * linQ G.Q y i := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hy.2.2 i]
    exact sum_congr rfl fun j _ => by rw [gap_lin]; ring
  have hl (j : J) : linQ (fun j i => G.A i j) x j = α * linQ (fun j i => G.Q i j) x j := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hx.2.2 j]
    exact sum_congr rfl fun i _ => by rw [gap_lin]; ring
  have he : 0 < ∑ i, x i * linQ G.Q y i := by
    refine sum_pos (fun i _ => mul_pos (hx.1 i) ?_) univ_nonempty
    obtain ⟨j,hj⟩ := hy.2.1 i
    refine sum_pos' (fun j _ => ?_) ⟨j,mem_univ _,?_⟩
    · exact mul_nonneg (by exact_mod_cast (G.nonneg i _)) (hy.1 _).le
    · exact mul_pos (by exact_mod_cast (lt_of_le_of_ne (G.nonneg i j) (Ne.symm hj))) (hy.1 _)
  let := Module.Finite.span_of_finite ℚ (Set.finite_range (linQ G.Q y))
  have h := pencil_degree α G.A G.Q x y hr hl he.ne'
    (Submodule.span ℚ (Set.range (linQ G.Q y))) (fun i => Submodule.subset_span (Set.mem_range_self i))
  exact h.2.trans (Game.linQ_rank G.Q y)

theorem limit_rank (ha : α ≠ 0) (H : G.Limit α) :
    (minpoly ℚ α).natDegree ≤ G.Q.rank := by
  obtain ⟨p,q,_,_,he⟩ := extract ha H
  exact (degree_le_rank he).trans (Matrix.rank_submatrix_le G.Q
    (Subtype.val (p:=p)) (Subtype.val (p:=q)))

theorem row_signs (ha : Irrational α) (H : G.Equalizers α) (i : I) :
    (∃ j, 0 < G.gap α i j) ∧ (∃ j, G.gap α i j < 0) := by
  obtain ⟨_,y,_,hy⟩ := H
  obtain ⟨j,hj⟩ := hy.2.1 i
  have h : y j * G.gap α i j ≠ 0 := by
    refine mul_ne_zero (hy.1 _).ne' ?_
    rw [gap_eq]
    refine mul_ne_zero (by exact_mod_cast (show G.Q i j ≠ 0 from hj)) ?_
    exact sub_ne_zero.mpr fun e => ha ⟨G.reward i j,e⟩
  constructor
  · by_contra! ht
    exact h ((sum_eq_zero_iff_of_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (hy.1 k).le (ht k))).mp (hy.2.2 i) j (mem_univ _))
  · by_contra! ht
    exact h ((sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg
      (hy.1 k).le (ht k))).mp (hy.2.2 i) j (mem_univ _))

theorem sign_core (ha : Irrational α) (H : G.Limit α) :
    ∃ (p : I → Prop) (q : J → Prop),
      (minpoly ℚ α).natDegree ≤ Fintype.card (Subtype p) ∧
      (minpoly ℚ α).natDegree ≤ Fintype.card (Subtype q) ∧
      (∀ i : Subtype p, (∃ j : Subtype q, 0 < G.gap α i j) ∧
        (∃ j : Subtype q, G.gap α i j < 0)) ∧
      (∀ j : Subtype q, (∃ i : Subtype p, 0 < G.gap α i j) ∧
        (∃ i : Subtype p, G.gap α i j < 0)) := by
  obtain ⟨p,q,_,_,he⟩ := extract ha.ne_zero H
  have h := degree_le_rank he
  have hi := h.trans (Matrix.rank_le_card_height _)
  have hj := h.trans (Matrix.rank_le_card_width _)
  exact ⟨p,q,hi,hj,row_signs ha he,row_signs ha (swap he)⟩

def endings (G : Weighted I J) := {z : I × J // ¬G.loop z.1 z.2}

instance (G : Weighted I J) : Fintype G.endings :=
  inferInstanceAs (Fintype {z : I × J // ¬G.loop z.1 z.2})

theorem restrict_endings (G : Weighted I J) (p : I → Prop) (q : J → Prop) :
    Fintype.card (G.restrict p q).endings ≤ Fintype.card G.endings := by
  let f : (G.restrict p q).endings → G.endings :=
    fun z => ⟨(z.val.1.val,z.val.2.val),z.property⟩
  exact Fintype.card_le_of_injective f fun _ _ he => Subtype.ext (Prod.ext
    (Subtype.ext (congrArg (fun z : G.endings => z.val.1) he))
    (Subtype.ext (congrArg (fun z : G.endings => z.val.2) he)))

omit [Fintype I] [Fintype J] in
theorem active {i : I} {j : J} (h : G.gap α i j ≠ 0) : ¬ G.loop i j := by
  intro he
  exact h (by simp [gap,he])

theorem paired_map (ha : Irrational α) (H : G.Equalizers α) :
    ∃ (u v : I → J) (f : I × Bool → G.endings), Function.Injective f ∧
      (∀ i, 0 < G.gap α i (u i)) ∧ (∀ i, G.gap α i (v i) < 0) ∧
      (∀ i b, (f (i,b)).val = (i,if b then u i else v i)) := by
  choose u hu using (fun i => (row_signs ha H i).1)
  choose v hv using (fun i => (row_signs ha H i).2)
  let f : I × Bool → G.endings := fun z =>
    ⟨(z.1,if z.2 then u z.1 else v z.1), by
      dsimp only
      split
      · exact active (hu _).ne'
      · exact active (hv _).ne⟩
  refine ⟨u,v,f,?_,hu,hv,fun _ _ => rfl⟩
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have he : i = j := congrArg (fun z : G.endings => z.val.1) h
  subst j
  have hn : u i ≠ v i := by
    intro he'
    exact (hv i).not_ge (he' ▸ (hu i).le)
  have h' := congrArg (fun z : G.endings => z.val.2) h
  cases b <;> cases c <;> simp [f,hn,Ne.symm hn] at h' ⊢

theorem two_per_row (ha : Irrational α) (H : G.Equalizers α) :
    2 * Fintype.card I ≤ Fintype.card G.endings := by
  obtain ⟨_,_,f,hf,_⟩ := paired_map ha H
  simpa [Fintype.card_prod,mul_comm] using Fintype.card_le_of_injective f hf

theorem absorbing_lower (ha : Irrational α) (H : G.Limit α) :
    2 * (minpoly ℚ α).natDegree ≤ Fintype.card G.endings := by
  obtain ⟨p,q,_,_,he⟩ := extract ha.ne_zero H
  have h := (degree_le_rank he).trans (Matrix.rank_le_card_height _)
  exact (Nat.mul_le_mul_left 2 h).trans ((two_per_row ha he).trans (restrict_endings _ p q))

end Graviterra.Absorption.Weighted

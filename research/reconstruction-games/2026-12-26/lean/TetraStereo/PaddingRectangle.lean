module
public import TetraStereo.PaddingCopies
public import TetraStereo.PaddingPlacement

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI).

SMALL §8. Sharp continuation counts at arbitrary rectangular sizes in
deterministic recursive games, including prescribed positions. -/
noncomputable section
namespace Graviterra.Absorption.Game
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α : ℝ}

def minimumActions (α : ℝ) : ℕ :=
  if Irrational α then max 3 (minpoly ℚ α).natDegree else 1

theorem minimumActions_pos (α : ℝ) : 0 < minimumActions α := by
  unfold minimumActions
  split <;> omega

theorem Limit.minimumActions_le (H : G.Limit α) :
    minimumActions α ≤ min (Fintype.card I) (Fintype.card J) := by
  unfold minimumActions
  split
  · exact (LowerBounds ‹Irrational α› H).2.1
  · obtain ⟨_,_,x,y,_⟩ := H
    obtain ⟨i,_⟩ := pos_mass (x 0)
    obtain ⟨j,_⟩ := pos_mass (y 0)
    exact le_min (Fintype.card_pos_iff.mpr ⟨i⟩) (Fintype.card_pos_iff.mpr ⟨j⟩)

/-- Fewer loops than actions on either side leaves an everywhere
absorbing row and an everywhere absorbing column available to copy. -/
theorem spare_actions (G : Game I J)
    (h : Fintype.card G.continuations < min (Fintype.card I) (Fintype.card J)) :
    (∃ i, ∀ j, ¬G.loop i j) ∧ (∃ j, ∀ i, ¬G.loop i j) := by
  constructor
  · by_contra! hf
    apply (lt_min_iff.mp h).1.not_ge
    exact Fintype.card_le_of_surjective (fun z : G.continuations => z.val.1)
      (fun i => ⟨⟨(i,(hf i).choose),(hf i).choose_spec⟩,rfl⟩)
  · by_contra! hf
    apply (lt_min_iff.mp h).2.not_ge
    exact Fintype.card_le_of_surjective (fun z : G.continuations => z.val.2)
      (fun j => ⟨⟨((hf j).choose,j),(hf j).choose_spec⟩,rfl⟩)

/-- The minimum count is attained at every admissible pair of action
counts. In the rational case every pair absorbs immediately. -/
theorem rectangular_optimum (ha : IsAlgebraic ℚ α)
    (hs : minimumActions α ≤ min (Fintype.card I) (Fintype.card J)) :
    ∃ G : Game I J, Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree ∧
      G.Equalizers α ∧ G.StrongValue α ∧ G.Uniform α ∧ G.Discounted α ∧ G.Limit α := by
  obtain ⟨hp,hq⟩ := lt_min_iff.mp ((minimumActions_pos α).trans_le hs)
  let : Nonempty I := Fintype.card_pos_iff.mp hp
  let : Nonempty J := Fintype.card_pos_iff.mp hq
  suffices ∃ G : Game I J, Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree ∧
      G.Equalizers α by
    obtain ⟨G,hc,h⟩ := this
    have t := strong h
    exact ⟨G,hc,h,t,t.uniform,t.discounted,has_limit t⟩
  by_cases hi : Irrational α
  · obtain ⟨n,W,hn,he,hw,_⟩ := both_minima hi ha
    have lt : Fintype.card W.continuations < min (Fintype.card (Fin n)) (Fintype.card (Fin n)) := by
      rw [min_self,Fintype.card_fin]
      omega
    obtain ⟨⟨i,hr⟩,⟨j,hc⟩⟩ := spare_actions W lt
    rw [minimumActions,ite_eq_left hi,← hn] at hs
    obtain ⟨hr',hc'⟩ := le_min_iff.mp hs
    obtain ⟨f,g,_,_,hfg,heq⟩ := pad_absorbing hw hr hc
      (R := I) (C := J) (by simpa using hr') (by simpa using hc')
    exact ⟨W.copies f g,by rw [heq,he],hfg⟩
  · have hr : α ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp hi
    obtain ⟨a,rfl⟩ := hr
    let W : Game I J := ⟨fun _ _ => False,fun _ _ => a⟩
    have he : Fintype.card W.continuations = 0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun z => z.property⟩
    have hd : (minpoly ℚ (a : ℝ)).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨a,by simp⟩
    exact ⟨W,by rw [he,hd],fun _ => 1,fun _ => 1,
      by simp [rowEqual,gap,W],by simp [colEqual,gap,W]⟩

/-- The minimum placement can be prescribed in advance. The input
rewards are irrelevant and only the loop predicate is retained. -/
theorem prescribed_minimum_mask (G : Game I J)
    (he : Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree)
    (ha : IsAlgebraic ℚ α)
    (hs : minimumActions α ≤ min (Fintype.card I) (Fintype.card J))
    (hr : Function.Injective (fun z : G.continuations => z.val.1))
    (hc : Function.Injective (fun z : G.continuations => z.val.2)) :
    ∃ W : Game I J, W.loop = G.loop ∧ W.Equalizers α ∧ W.StrongValue α ∧
      W.Uniform α ∧ W.Discounted α ∧ W.Limit α := by
  obtain ⟨hp,hq⟩ := lt_min_iff.mp ((minimumActions_pos α).trans_le hs)
  let : Nonempty I := Fintype.card_pos_iff.mp hp
  let : Nonempty J := Fintype.card_pos_iff.mp hq
  obtain ⟨W,hw,h,_,_,_,hl⟩ := rectangular_optimum ha hs
  let e : W.continuations ≃ G.continuations := Fintype.equivOfCardEq (by omega)
  obtain ⟨σ,τ,ht⟩ := relabel_continuations hl hw
    ⟨fun z => (e z).val.1, hr.comp e.injective⟩ ⟨fun z => (e z).val.2, hc.comp e.injective⟩
  have h' := copy_equalizers h σ.symm.surjective τ.symm.surjective
  have t := strong h'
  refine ⟨W.copies σ.symm τ.symm,?_,h',t,t.uniform,t.discounted,has_limit t⟩
  funext i j
  apply propext
  change W.loop (σ.symm i) (τ.symm j) ↔ G.loop i j
  rw [ht,σ.apply_symm_apply,τ.apply_symm_apply]
  constructor
  · rintro ⟨z,a,b⟩
    rw [a,b]
    exact (e z).property
  · intro hij
    obtain ⟨z,hz⟩ := e.surjective ⟨(i,j),hij⟩
    exact ⟨z,congrArg (fun w : G.continuations => w.val.1) hz.symm,
      congrArg (fun w : G.continuations => w.val.2) hz.symm⟩

/-- At the minimum count these conditions are necessary and sufficient
for a mask to admit rational rewards with the given limiting value. -/
theorem minimum_mask_iff (G : Game I J)
    (he : Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree) :
    (∃ w : I → J → ℚ, ({G with reward := w} : Game I J).Limit α) ↔
    IsAlgebraic ℚ α ∧ minimumActions α ≤ min (Fintype.card I) (Fintype.card J) ∧
      Function.Injective (fun z : G.continuations => z.val.1) ∧
      Function.Injective (fun z : G.continuations => z.val.2) := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨algebraic_limit h,h.minimumActions_le,
      continuation_placement (G := {G with reward := w}) h he⟩
  · rintro ⟨ha,hs,hr,hc⟩
    obtain ⟨W,hw,_,_,_,_,hl⟩ := prescribed_minimum_mask G he ha hs hr hc
    refine ⟨W.reward,?_⟩
    rw [← hw]
    exact hl

end Graviterra.Absorption.Game

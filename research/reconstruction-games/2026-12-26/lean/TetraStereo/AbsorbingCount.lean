module
public import TetraStereo.AbsorbingRank

/-! Graviterra • count absorbing pairs, and characterize the case of equality. -/
@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical
namespace Graviterra.Absorption.Game
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α : ℝ}

def endings (G : Game I J) := {z : I × J // ¬G.loop z.1 z.2}

instance (G : Game I J) : Fintype G.endings :=
  inferInstanceAs (Fintype {z : I × J // ¬G.loop z.1 z.2})

theorem restrict_endings (G : Game I J) (p : I → Prop) (q : J → Prop) :
    Fintype.card (G.restrict p q).endings ≤ Fintype.card G.endings := by
  let f : (G.restrict p q).endings → G.endings :=
    fun z => ⟨(z.val.1.val,z.val.2.val),z.property⟩
  exact Fintype.card_le_of_injective f fun _ _ he => Subtype.ext (Prod.ext
    (Subtype.ext (congrArg (fun z : G.endings => z.val.1) he))
    (Subtype.ext (congrArg (fun z : G.endings => z.val.2) he)))

theorem flip_endings (G : Game I J) :
    Fintype.card G.flip.endings = Fintype.card G.endings := by
  refine Fintype.card_congr ⟨fun z => ⟨z.val.swap,z.property⟩,fun z => ⟨z.val.swap,z.property⟩,
    fun _ => rfl,fun _ => rfl⟩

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
    2 * max 3 (minpoly ℚ α).natDegree ≤ Fintype.card G.endings := by
  obtain ⟨p,q,_,_,he⟩ := extract ha.ne_zero H
  have h := (lower ha he).trans (min_le_left _ _)
  exact (Nat.mul_le_mul_left 2 h).trans ((two_per_row ha he).trans (restrict_endings _ p q))

theorem paired (ha : Irrational α) (H : G.Equalizers α)
    (hi : Fintype.card G.endings ≤ 2 * Fintype.card I)
    (hj : Fintype.card I = Fintype.card J) :
    ∃ (u v : I ≃ J), (∀ i, u i ≠ v i) ∧ (∀ i j, ¬G.loop i j ↔ j = u i ∨ j = v i) := by
  obtain ⟨u,v,f,hf,hu,hv,he⟩ := paired_map ha H
  have hsurj : Function.Surjective f := by
    refine ((Fintype.bijective_iff_injective_and_card f).mpr ?_).2
    exact ⟨hf,le_antisymm (Fintype.card_le_of_injective f hf)
      (by simpa [Fintype.card_prod,mul_comm] using hi)⟩
  have hpair (i j) : ¬ G.loop i j ↔ j = u i ∨ j = v i := by
    constructor
    · intro h
      obtain ⟨⟨k,b⟩,h'⟩ := hsurj ⟨(i,j),h⟩
      have e : (i,j) = (k,if b then u k else v k) := (congrArg Subtype.val h').symm.trans (he k b)
      obtain ⟨rfl,hj⟩ := Prod.mk.inj e
      cases b <;> simp_all only [Bool.false_eq_true,ite_true,ite_false] <;> tauto
    · rintro (rfl|rfl)
      · exact active (hu i).ne'
      · exact active (hv i).ne
  have hu' : Function.Surjective u := by
    intro j
    obtain ⟨i,h⟩ := (row_signs ha (swap H) j).1
    change 0 < G.gap α i j at h
    rcases (hpair i j).mp (active h.ne') with rfl|rfl
    · exact ⟨i,rfl⟩
    · exact False.elim ((hv i).not_ge h.le)
  have hv' : Function.Surjective v := by
    intro j
    obtain ⟨i,h⟩ := (row_signs ha (swap H) j).2
    change G.gap α i j < 0 at h
    rcases (hpair i j).mp (active h.ne) with rfl|rfl
    · exact False.elim ((hu i).not_ge h.le)
    · exact ⟨i,rfl⟩
  refine ⟨Equiv.ofBijective u ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hu',hj⟩),
    Equiv.ofBijective v ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hv',hj⟩),
    fun i h => ?_,hpair⟩
  change u i = v i at h
  exact (hv i).not_ge (h ▸ (hu i).le)

end Graviterra.Absorption.Game


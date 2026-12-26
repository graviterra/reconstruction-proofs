module
public import TetraStereo.MaskExtra

@[expose] public section
/-! Graviterra · A sharp price obstruction for all continuation-minimal masks. -/
noncomputable section
namespace Graviterra.Absorption.MaskPrice
open Finset Matrix Filter Topology Graviterra.Construction Game
open scoped Classical
variable {n : ℕ} {α η ρ : ℝ}


theorem only_one {I : Type} [Fintype I] [Nonempty I] {G : Game I I}
    (h : Stationary G α η) (hc : Fintype.card G.continuations + 1 ≤ (minpoly ℚ α).natDegree)
    (i j k : I) (hj : G.loop i j) (hk : G.loop i k) : j = k := by
  obtain ⟨x,y,hx,hy,_⟩ := h
  have hd := live_bound (G := G) (α := α) ⟨x,y,hx,hy⟩
  let f : G.continuations → G.live := fun z => ⟨z.val.1,z.val.2,z.property⟩
  have hs : Function.Surjective f := by
    rintro ⟨i,j,hij⟩
    exact ⟨⟨(i,j),hij⟩,rfl⟩
  have hi : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs,by
      have ht := Fintype.card_le_of_surjective f hs
      omega⟩).1
  exact congrArg (fun z : G.continuations => z.val.2)
    (hi (a₁ := ⟨(i,j),hj⟩) (a₂ := ⟨(i,k),hk⟩) rfl)

/-- All continuation-minimal masks incur an inverse-linear cost, independently
of where the continuing cells are placed. -/
theorem scarce_lower (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ((n:ℝ)+1)*η < 1 →
      ∀ G : Game (Fin (n+1)) (Fin (n+1)), Stationary G α η →
        Fintype.card G.continuations ≤ n → c/η ≤ height G α := by
  obtain ⟨L,hL,hQ⟩ := all_weights n
  have hg : 0 < |Construction.gap n α| := abs_pos.mpr (gap_ne α ha)
  refine ⟨|Construction.gap n α| / (2*((n:ℝ)+1)*L),by positivity,fun η hp hη G hs hc => ?_⟩
  obtain ⟨u,v,x,y,hq,hb,hx,hy,hr,hl,eq⟩ := rapid_matrices ha.ne_zero
    hd (Fintype.card_fin _) (Fintype.card_fin _) hs.rapid
  let R := G.incidence.submatrix u v
  have hz (i j) (h : R i j = 0) : G.loop (u i) (v j) := by
    by_contra hn
    change G.Q (u i) (v j) = 0 at h
    simp [Q,hn] at h
  have hS : SingleLoop R := fun i j k hj hk => v.injective
    (only_one hs (by omega) _ _ _ (hz i j hj) (hz i k hk))
  have ht := single_bound α hd _ _ x y η (height G α) hp hη hq hb hS hx hy hr hl
    (fun i j => by rw [eq];exact point_le _ _)
  have hh : 0 ≤ height G α := (abs_nonneg _).trans (point_le 0 0)
  have hf := ht.trans (mul_le_mul_of_nonneg_right (hQ _ hq) (by positivity))
  rw [div_le_iff₀ hp,div_le_iff₀ (by positivity)]
  exact hf.trans (by apply le_of_eq;ring)

theorem pattern_count {G : Game (Fin (n+1+1+1)) (Fin (n+1+1+1))}
    (h : ∀ i j, G.loop i j ↔ (i=j ∧ j ≠ 0) ∨
      (i=(penult n).succ ∧ j=(Fin.last _).succ)) :
    Fintype.card G.continuations = n+1+1+1 := by
  have hh : penult n ≠ Fin.last (n+1) := Fin.castSucc_ne_last _
  let f : Option (Fin (n+1+1)) → G.continuations
    | none => ⟨((penult n).succ,(Fin.last _).succ),(h _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
    | some i => ⟨(i.succ,i.succ),(h _ _).mpr (Or.inl ⟨rfl,i.succ_ne_zero⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j e
      have h1 := congrArg (fun z : G.continuations => z.val.1) e
      have h2 := congrArg (fun z : G.continuations => z.val.2) e
      cases i <;> cases j <;> simp [f] at h1 h2 ⊢ <;> grind
    · rintro ⟨⟨i,j⟩,hij⟩
      rcases (h i j).mp hij with ⟨rfl,hi⟩|⟨rfl,rfl⟩
      · exact ⟨some (i.pred hi),Subtype.ext (by simp [f])⟩
      · exact ⟨none,rfl⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f hf)).symm

end Graviterra.Absorption.MaskPrice

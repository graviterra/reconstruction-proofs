module
public import TetraStereo.AbsorbingCount
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Graviterra • pairing at full degree forces a single cycle. -/
@[expose] public noncomputable section
open Module Matrix Finset Equiv
open scoped Classical
namespace Graviterra.Absorption.Game
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α : ℝ}

theorem closed_equalizers (H : G.Equalizers α) (p : I → Prop) (q : J → Prop)
    (he : ∀ i j, ¬ G.loop i j → (p i ↔ q j)) : (G.restrict p q).Equalizers α := by
  obtain ⟨x,y,hx,hy⟩ := H
  refine ⟨fun i => x i,fun j => y j,⟨fun i => hx.1 _,?_,?_⟩,⟨fun j => hy.1 _,?_,?_⟩⟩
  · intro j
    obtain ⟨i,h⟩ := hx.2.1 j
    exact ⟨⟨i,(he i j h).mpr j.property⟩,h⟩
  · intro j
    refine Eq.trans ?_ (hx.2.2 j)
    refine @Fintype.sum_of_injective _ _ _ _ _ _ Subtype.val Subtype.val_injective _ _
      ?_ (fun _ => rfl)
    intro i h
    have hi : G.loop i j := by
      by_contra hn
      exact h ⟨⟨i,(he _ _ hn).mpr j.property⟩,rfl⟩
    simp [gap,hi]
  · intro i
    obtain ⟨j,h⟩ := hy.2.1 i
    exact ⟨⟨j,(he i j h).mp i.property⟩,h⟩
  · intro i
    refine Eq.trans ?_ (hy.2.2 i)
    refine @Fintype.sum_of_injective _ _ _ _ _ _ Subtype.val Subtype.val_injective _ _
      ?_ (fun _ => rfl)
    intro j h
    have hj : G.loop i j := by
      by_contra hn
      exact h ⟨⟨j,(he _ _ hn).mp i.property⟩,rfl⟩
    simp [gap,hj]

theorem orbit_full (H : G.Equalizers α) (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (p : I → Prop) (q : J → Prop) (hp : Nonempty (Subtype p))
    (he : ∀ i j, ¬ G.loop i j → (p i ↔ q j)) : ∀ i, p i := by
  have h := (equalizers_degree _ (closed_equalizers H p q he)).2.1
  rw [hd] at h
  have hinj := Subtype.val_injective (p:=p)
  have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj,le_antisymm (Fintype.card_le_of_injective _ hinj) h⟩).2
  intro i
  obtain ⟨j,rfl⟩ := hsurj i
  exact j.property

theorem paired_cycle (H : G.Equalizers α) (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (u v : I ≃ J) (hpair : ∀ i j, ¬G.loop i j ↔ j = u i ∨ j = v i) :
    Perm.IsCycleOn (v.trans u.symm) (↑(univ : Finset I)) := by
  let π : Perm I := v.trans u.symm
  refine ⟨by rw [coe_univ];exact π.bijective.bijOn_univ,?_⟩
  intro a _ b _
  let p := Perm.SameCycle π a
  refine orbit_full H hd p (fun j => p (u.symm j)) ⟨⟨a,Perm.SameCycle.rfl⟩⟩ ?_ b
  intro i j h
  rcases (hpair i j).mp h with rfl|rfl
  · rw [u.symm_apply_apply]
  · exact Perm.sameCycle_apply_right.symm

theorem cycle_contradiction [Nonempty I] (π : Perm I)
    (hπ : π.IsCycleOn (↑(univ : Finset I))) (he : Even (Fintype.card I))
    (hs : ∀ z : I → ℚ, ∃ w : I → ℚ, ∀ i, w i + w (π i) = z i) : False := by
  let a : I := Classical.arbitrary I
  obtain ⟨w,hw⟩ := hs (fun i => if i = a then 1 else 0)
  have hz (k : ℕ) (hk : k < Fintype.card I) :
      w ((π ^ k) a) + w ((π ^ (k+1)) a) = if k = 0 then 1 else 0 := by
    have h : (π ^ k) a = a ↔ k = 0 := by
      rw [hπ.pow_apply_eq (mem_univ a),card_univ]
      exact ⟨fun h => Classical.byContradiction fun hn => (not_le.mpr hk) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h),
        fun h => h ▸ dvd_zero _⟩
    simpa only [pow_succ',Perm.mul_apply,h] using hw ((π^k) a)
  have step (k : ℕ) (hk : k+k+2 ≤ Fintype.card I) :
      w ((π^(k+k+2)) a) = w a - 1 := by
    induction k with
    | zero =>
      have h₀ := hz 0 (by omega)
      have h₁ := hz 1 (by omega)
      norm_num at h₀ h₁ ⊢
      linarith
    | succ k ih =>
      have h₀ := hz (k+k+2) (by omega)
      have h₁ := hz (k+k+3) (by omega)
      rw [ite_eq_right (by omega)] at h₀ h₁
      rw [show k.succ+k.succ+2 = k+k+3+1 by omega]
      linarith [ih (by omega)]
  obtain ⟨k,hk⟩ := he
  have hpos := Fintype.card_pos (α:=I)
  have ht := step (k-1) (by omega)
  rw [show k-1+(k-1)+2 = #(univ : Finset I) by rw [card_univ];omega,
    hπ.pow_card_apply (mem_univ a)] at ht
  linarith

end Graviterra.Absorption.Game


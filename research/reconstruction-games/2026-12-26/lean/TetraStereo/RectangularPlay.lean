module
public import TetraStereo.RectangularLower
public import TetraStereo.ConstructionCubic
public import TetraStereo.SpectralLimit

/-! Graviterra • from full-degree behavioral optima to the hypotheses of the price bounds. -/
@[expose] public noncomputable section
open Matrix Module Finset
open scoped Classical
open Graviterra.Construction
open Graviterra.Spectral (MaxSecure MinSecure Live optimal_history limit_equalizers)
namespace Graviterra.Absorption.Game
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α η : ℝ} {n : ℕ}

/-- Security at the limit and a bound against each pure opposing action at each live history. -/
def RapidValue (G : Game I J) (α η : ℝ) : Prop :=
  G.Limit α ∧ ∃ (r : Row I J) (c : Col I J),
    MaxSecure G α r ∧ MinSecure G α c ∧
    (∀ h, Live G h → ∀ j, (∑ i, (r h).p i * G.waiting i j) ≤ η) ∧
    (∀ h, Live G h → ∀ i, (∑ j, (c h).p j * G.waiting i j) ≤ η)

omit [Fintype J] in
theorem pointwise_rapid (x : Mix I) (j : J) (h : (∑ i, x.p i * G.waiting i j) ≤ η)
    (i : I) (hw : G.loop i j) : x.p i ≤ η := by
  have h' := single_le_sum (s:=univ) (f:=fun k => x.p k * G.waiting k j)
    (fun k _ => mul_nonneg (x.nonneg k) (by unfold waiting;split <;> norm_num)) (mem_univ i)
  simpa [waiting,hw] using h'.trans h

theorem rapid_start [Nonempty I] [Nonempty J] (ha : α ≠ 0)
    (hi : (minpoly ℚ α).natDegree = Fintype.card I)
    (hj : (minpoly ℚ α).natDegree = Fintype.card J) (h : G.RapidValue α η) :
    ∃ (x : Mix I) (y : Mix J),
      (∀ i, 0 < x.p i) ∧ (∀ j, 0 < y.p j) ∧
      (∀ i j, G.loop i j → x.p i ≤ η ∧ y.p j ≤ η) ∧
      (∀ j, ∑ i, x.p i * G.gap α i j = 0) ∧ (∀ i, ∑ j, y.p j * G.gap α i j = 0) := by
  obtain ⟨hlim,r,c,hr,hc,hw,hv⟩ := h
  obtain ⟨x,y,hx,hy⟩ := limit_equalizers ha hlim hi hj
  obtain ⟨_,hu,ht⟩ := optimal_history hx hy hi hj
  have hl : Live G [] := by simp [Live]
  have h₁ := hu r hr [] hl
  have h₂ := ht c hc [] hl
  refine ⟨normalize x hx.1,normalize y hy.1,norm_pos _ _ ,norm_pos _ _,?_,?_,?_⟩
  · intro i j e
    rw [←h₁,←h₂]
    exact ⟨pointwise_rapid _ _ (hw [] hl j) i e,
      pointwise_rapid (G:=G.flip) _ _ (hv [] hl i) j e⟩
  · intro j
    simp only [normalize,div_mul_eq_mul_div,← sum_div,hx.2.2,zero_div]
  · intro i
    simp only [normalize,div_mul_eq_mul_div,← sum_div,hy.2.2,zero_div]

/-- No ordering of the players' actions is presumed. -/
theorem rapid_matrices (ha : α ≠ 0) (hd : (minpoly ℚ α).natDegree = n+1)
    (hi : Fintype.card I = n+1) (hj : Fintype.card J = n+1)
    (h : G.RapidValue α η) :
    ∃ (u : Fin (n+1) ≃ I) (v : Fin (n+1) ≃ J) (x y : Vec n ℝ),
      let R := G.incidence.submatrix u v
      let B := (Matrix.of G.A).submatrix u v
      Binary R ∧ Legal R B ∧ Fast R x η ∧ Fast Rᵀ y η ∧
      cast B *ᵥ y = α • (cast R *ᵥ y) ∧ x ᵥ* cast B = α • (x ᵥ* cast R) ∧
      ∀ i j, cast B i j - α * cast R i j = G.gap α (u i) (v j) := by
  let u := (Fintype.equivFinOfCardEq hi).symm
  let v := (Fintype.equivFinOfCardEq hj).symm
  have : Nonempty I := ⟨u 0⟩
  have : Nonempty J := ⟨v 0⟩
  obtain ⟨x,y,hx,hy,hw,hl,hr⟩ := rapid_start ha (hd.trans hi.symm) (hd.trans hj.symm) h
  let R := G.incidence.submatrix u v
  let B := (Matrix.of G.A).submatrix u v
  have he (i j) : cast B i j - α * cast R i j = G.gap α (u i) (v j) :=
    (gap_lin G _ _ α).symm
  have hz (i j) (h : R i j = 0) : G.loop (u i) (v j) := by
    by_contra hn
    change G.Q (u i) (v j) = 0 at h
    simp [Q,hn] at h
  refine ⟨u,v,x.p ∘ u,y.p ∘ v,?_,?_,⟨fun _ => hx _,(u.sum_comp x.p).trans x.prob,
    fun i j e => (hw _ _ (hz i j e)).1⟩,⟨fun _ => hy _,(v.sum_comp y.p).trans y.prob,
    fun i j e => (hw _ _ (hz j i e)).2⟩,?_,?_,he⟩
  · intro i j
    change G.Q (u i) (v j) = 0 ∨ G.Q (u i) (v j) = 1
    unfold Q; split <;> simp
  · intro i j e
    change G.A (u i) (v j) = 0
    simp [A,hz i j e]
  · ext i
    change (∑ j, cast B i j * y.p (v j)) = α * ∑ j, cast R i j * y.p (v j)
    apply sub_eq_zero.mp
    rw [mul_sum,← sum_sub_distrib,← hr (u i),← Equiv.sum_comp v]
    exact sum_congr rfl fun j _ => by rw [←he];ring
  · ext j
    change (∑ i, x.p (u i) * cast B i j) = α * ∑ i, x.p (u i) * cast R i j
    apply sub_eq_zero.mp
    rw [mul_sum,← sum_sub_distrib,← hl (v j),← Equiv.sum_comp u]
    exact sum_congr rfl fun i _ => by rw [←he];ring

end Graviterra.Absorption.Game


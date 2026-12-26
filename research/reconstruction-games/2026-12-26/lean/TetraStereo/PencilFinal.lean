module
public import TetraStereo.PencilNormalize
public import TetraStereo.PencilNeighborhood

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField
namespace Graviterra.Absorption.Pencil

variable {I : Type} [Fintype I] [DecidableEq I]
variable {D Q : Matrix I I ℚ} {α : ℝ} {u : I → ℝ}

theorem law_of_equalizer (ha : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (hu : liftQ D *ᵥ u = α • (liftQ Q *ᵥ u)) (hq : IsUnit (liftQ Q).det)
    (hs : ∑ i, u i = 1) :
    Submodule.span ℚ (Set.range u) = ℚ⟮α⟯.toSubalgebra.toSubmodule ∧
    LinearIndependent ℚ u ∧
    ∀ z, liftQ D *ᵥ z = α • (liftQ Q *ᵥ z) → ∃ c : ℝ, z = c • u := by
  have E (v) (hv : liftQ D *ᵥ v = α • (liftQ Q *ᵥ v)) :
      liftQ (Q⁻¹ * D) *ᵥ v = α • v := by
    rw [map_mul,lift_inv Q hq,← mulVec_mulVec,hv,mulVec_smul,mulVec_mulVec,
      nonsing_inv_mul _ hq,one_mulVec]
  obtain ⟨he,hi⟩ := basis_of_sum ha hd (E _ hu) hs
  exact ⟨he,hi,fun z hz => unique_of_sum ha hd (E _ hu) hs z (E z hz)⟩

/-- The prescribed, exact absorption moment is independent of both
the positive accuracy and the degree. Both side laws are field bases. -/
theorem coarse (α ε μ : ℝ) (ha : IsAlgebraic ℚ α) (h0 : 0 < α) (h1 : α < 1)
    (he : 0 < ε) (hm : μ ∈ ℚ⟮α⟯) (hμ : 0 < μ) (hu : μ < 1) :
    ∃ n : ℕ, 0 < n ∧ ∃ D Q x y, Coarse α ε μ (n := n) D Q x y := by
  obtain ⟨n,hn,hp,T,v,w,hv,hw,h,_⟩ := algebraic_model α ha
  let : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  have hd : (minpoly ℚ α).natDegree = Fintype.card (Fin n) := by rw [←hn,Fintype.card_fin]
  obtain ⟨v',w',t,sv,sw,ht,hp',hv',hw'⟩ := prescribe ha hd hm hμ hv hw h
  obtain ⟨A,B,x,y,hx,hy,hen,hq,hd'⟩ := two_frames h0 h1 he hμ hu hv' hp' sv sw t ht
  let D := A * T * Bᵀ
  let Q := A * Bᵀ
  have hyr : liftQ Bᵀ *ᵥ y = v' := by rw [lift_transpose,mulVec_transpose,hy.exactLaw]
  have right : liftQ D *ᵥ y = α • (liftQ Q *ᵥ y) := by
    simp only [D,Q,map_mul,←mulVec_mulVec,hyr,hv',mulVec_smul]
  have left : x ᵥ* liftQ D = α • (x ᵥ* liftQ Q) := by
    simp only [D,Q,map_mul,←vecMul_vecMul,hx.exactLaw,hw',smul_vecMul]
  have norm : x ⬝ᵥ (liftQ Q *ᵥ y) = μ := by
    rw [show Q = A * Bᵀ from rfl,map_mul,←mulVec_mulVec,hyr,dotProduct_mulVec,hx.exactLaw,hp']
  have inv : IsUnit (liftQ Q).det := by
    rw [show Q = A * Bᵀ from rfl,map_mul,det_mul,lift_transpose,det_transpose]
    exact hx.inv.mul hy.inv
  obtain ⟨ys,yi,yl⟩ := law_of_equalizer ha hd right inv hy.sum
  have tx : liftQ Dᵀ *ᵥ x = α • (liftQ Qᵀ *ᵥ x) := by
    rw [lift_transpose,lift_transpose,mulVec_transpose,mulVec_transpose,left]
  obtain ⟨xs,xi,xl⟩ := law_of_equalizer ha hd tx (by rw [lift_transpose,det_transpose];exact inv)
    hx.sum
  simp only [lift_transpose,mulVec_transpose] at xl
  refine ⟨n,hp,D,Q,x,y,hn.symm,hx.sum,hy.sum,hx.pos,hy.pos,?_,?_,xs,ys,xi,yi,
    hen,hq,hd',right,left,norm,yl,xl,isUnit_of_lift inv⟩
  · simpa using hx.close
  · simpa using hy.close

end Graviterra.Absorption.Pencil

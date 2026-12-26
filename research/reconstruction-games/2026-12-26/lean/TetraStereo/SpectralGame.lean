module
public import TetraStereo.SpectralBinary

/-! # Graviterra. Full-degree bounds and rigidity for binary equalizers. -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Absorption Absorption.Game
open scoped Classical IntermediateField

variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {n : ℕ} {t a : ℝ}

theorem inv_degree {a : ℝ} (ha : IsAlgebraic ℚ a) :
    (minpoly ℚ (a⁻¹:ℝ)).natDegree = (minpoly ℚ a).natDegree := by
  have h : ℚ⟮a⁻¹⟯ = ℚ⟮a⟯ := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact inv_mem (IntermediateField.mem_adjoin_simple_self ℚ a)
    · simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℚ a⁻¹)
  rw [← IntermediateField.adjoin.finrank (IsAlgebraic.inv_iff.mpr ha).isIntegral,
    ← IntermediateField.adjoin.finrank ha.isIntegral,h]

theorem dual_degree {a : ℝ} (ha : IsAlgebraic ℚ a) :
    (minpoly ℚ (1-a)).natDegree = (minpoly ℚ a).natDegree := by
  have h : ℚ⟮1-a⟯ = ℚ⟮a⟯ := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact sub_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self ℚ a)
    · simpa using sub_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self ℚ (1-a))
  rw [← IntermediateField.adjoin.finrank ((isAlgebraic_one (R:=ℚ) (A:=ℝ)).sub ha).isIntegral,
    ← IntermediateField.adjoin.finrank ha.isIntegral,h]

theorem law_rigid {E : J → Finset J} {y : J → ℝ} (h : Law E a y)
    (hc : Fintype.card J = n+1) (ha : IsAlgebraic ℚ a) (hd : (minpoly ℚ a).natDegree = n+1)
    (hp : 0 < a) (g : Endpoint n (n+1) t) (hle : a ≤ t) (hne : ∀ i, i ∉ E i) :
    a = t ∧ Shape E n (n+1) := by
  let z : ℂ := (a⁻¹:ℝ)
  have hz : Polynomial.aeval z (mask ℚ E).charpoly = 0 :=
    (mask_root _ _).mpr ⟨_,h.eigen y hp⟩
  have hd' : (minpoly ℚ z).natDegree = Fintype.card J := by
    let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
    change (minpoly ℚ (f a⁻¹)).natDegree = _
    rw [minpoly.algHom_eq f f.injective, inv_degree ha,hd,hc]
  have hi := (mask_irr_iff hz).mpr hd'
  have hr : t⁻¹ ≤ ‖z‖ := by
    rw [show z = (a⁻¹:ℝ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (inv_le_inv₀ g.pos hp).mpr hle
  obtain ⟨s,f⟩ := endpoint_exists (n:=n) (l:=n) ⟨g.size.1,Or.inr rfl⟩
  rcases above_path g f hc hi hz hr with ⟨he,heq⟩ | ⟨he,_⟩
  · exact ⟨inv_injective (Complex.ofReal_injective heq),he⟩
  · have := he.no_loop f.size hne
    omega

theorem binary_lower (g : Endpoint n (n+1) t) (h : Binary G) (he : G.Equalizers a)
    (hd : (minpoly ℚ a).natDegree = n+1)
    (hi : Fintype.card I = n+1) (hj : Fintype.card J = n+1) (hle : a ≤ t) :
    a = t ∧ Table G n := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have halg := (equalizers_degree G he).1
  obtain ⟨x,v,hx,hv⟩ := he
  let y := Game.normalize v hv.1
  have hy := normlaw hv
  have hp := val_positive h hv (by have := g.size.1; omega)
  have hs := (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)).trans_lt g.below
  obtain ⟨p,hw⟩ := win_permutation h x y hx hy hp hs hi hj
  let E (j : J) := univ.filter (G.loop (p.symm j))
  have hdg (j : J) : j ∉ E j := by
    have hu := ((hw (p.symm j) j).mpr (p.apply_symm_apply _)).1
    simp [E,hu]
  have hL : Law E a y.p := by
    refine ⟨hy.1,y.prob,fun j => ?_⟩
    have hsum : (∑ k, y.p k * G.gap a (p.symm j) k) = 0 := hy.2.2 _
    have hw' : univ.filter (Win G (p.symm j)) = {j} := by
      ext k
      simp [hw,eq_comm]
    rw [win_balance h,hw',sum_singleton,y.prob] at hsum
    exact sub_eq_zero.mp hsum
  obtain ⟨ha,q,hq⟩ := law_rigid hL hj halg hd hp g hle hdg
  refine ⟨ha,h,p.trans q,q,fun i j => ⟨?_,?_⟩⟩
  · have H := hq (p i) j
    simpa [E,show ¬n+1 ≤ (q (p i)).val from not_le.mpr (q (p i)).isLt,
      (q (p i)).isLt] using H
  · rw [hw,Equiv.trans_apply,q.injective.eq_iff,eq_comm]

theorem binary_bounds (g : Endpoint n (n+1) t) (h : Binary G) (he : G.Equalizers a)
    (hd : (minpoly ℚ a).natDegree = n+1)
    (hi : Fintype.card I = n+1) (hj : Fintype.card J = n+1) :
    t ≤ a ∧ a ≤ 1-t ∧ (a=t → Table G n) ∧ (a=1-t → Table (dual G) n) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hd' := (dual_degree (equalizers_degree G he).1).trans hd
  have hl := binary_lower g h he hd hi hj
  have hu := binary_lower g h.dual_ok (dual_eq he) hd' hi hj
  refine ⟨?_,?_,fun h' => (hl h'.le).2,fun h' => (hu (by linarith)).2⟩
  · by_contra! hh
    exact hh.ne (hl hh.le).1
  · by_contra! hh
    linarith [(hu (by linarith)).1]

end Graviterra.Spectral

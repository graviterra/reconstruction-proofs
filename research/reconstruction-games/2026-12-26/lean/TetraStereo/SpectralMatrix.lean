module
public import TetraStereo.SpectralRealization
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Graviterra. The zero-one matrix problem in characteristic-polynomial form. -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Polynomial Module.End
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : I → Finset I} {n l : ℕ} {t : ℝ} {z : ℂ}

def mask (R : Type*) [Zero R] [One R] (E : I → Finset I) : Matrix I I R :=
  Matrix.of fun i j => if j ∈ E i then 0 else 1

omit [Fintype I] in
theorem mask_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (E : I → Finset I) : (mask R E).map φ = mask S E := by
  ext i j
  simp only [mask,Matrix.map_apply,Matrix.of_apply]
  split <;> simp

theorem mask_root {R : Type*} [CommRing R] [Algebra R ℂ] (E : I → Finset I) (z : ℂ) :
    aeval z (mask R E).charpoly = 0 ↔ ∃ v, Eigen E z v := by
  rw [aeval_def,eval₂_eq_eval_map,←Matrix.charpoly_map,mask_map,
    ←Matrix.charpoly_mulVecLin,←IsRoot.def,←hasEigenvalue_iff_isRoot_charpoly]
  have hv (v : I → ℂ) (i : I) :
      (mask ℂ E).mulVecLin v i = (∑ j, v j) - ∑ j ∈ E i, v j := by
    rw [← sum_sdiff_eq_sub (subset_univ _)]
    simp [Matrix.mulVec,dotProduct,mask,sum_filter,Finset.sdiff_eq_filter]
  constructor
  · intro h
    obtain ⟨v,hv'⟩ := h.exists_hasEigenvector
    refine ⟨v,hv'.2,fun i => ?_⟩
    rw [←hv,hv'.apply_eq_smul]
    rfl
  · rintro ⟨v,hv'⟩
    apply hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨mem_eigenspace_iff.mpr ?_,hv'.ne⟩
    funext i
    rw [hv,←hv'.eq]
    rfl

theorem mask_irr_iff (h : aeval z (mask ℚ E).charpoly = 0) :
    Irreducible (mask ℚ E).charpoly ↔ (minpoly ℚ z).natDegree = Fintype.card I := by
  have hm := (mask ℚ E).charpoly_monic
  constructor
  · intro hi
    rw [←minpoly.eq_of_irreducible_of_monic hi h hm, Matrix.charpoly_natDegree_eq_dim]
  · intro hd
    have hz : IsIntegral ℚ z := ⟨_,hm,h⟩
    have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hz) hm
      (minpoly.dvd ℚ z h) (by rw [hd,Matrix.charpoly_natDegree_eq_dim])
    rw [he]
    exact minpoly.irreducible hz

theorem Shape.root {R : Type*} [CommRing R] [Algebra R ℂ] [Algebra R ℝ] [IsScalarTower R ℝ ℂ]
    (h : Shape E n l) (g : Endpoint n l t) : aeval (t⁻¹:ℝ) (mask R E).charpoly = 0 := by
  obtain ⟨y,hy⟩ := h.law g
  have he : aeval (algebraMap ℝ ℂ t⁻¹) (mask R E).charpoly = 0 :=
    (mask_root _ _).mpr ⟨_,hy.eigen y g.pos⟩
  rw [aeval_algebraMap_apply] at he
  exact (algebraMap ℝ ℂ).injective (by rw [he,map_zero])

theorem Shape.charpoly (h : Shape E n l) (g : Endpoint n l t) :
    (mask ℚ E).charpoly = minpoly ℚ t⁻¹ ∧ Irreducible (mask ℚ E).charpoly := by
  have hp := h.root (R:=ℚ) g
  obtain ⟨p,_⟩ := h
  have hc : Fintype.card I = n+1 := (Fintype.card_congr p).trans (Fintype.card_fin _)
  have hd := (endpoint_degree g.size g.pos g.eq).2
  have hm := (mask ℚ E).charpoly_monic
  have heq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic g.integral) hm
    (minpoly.dvd ℚ t⁻¹ hp) (by rw [hd,Matrix.charpoly_natDegree_eq_dim,hc])
  exact ⟨heq,by rw [heq]; exact minpoly.irreducible g.integral⟩

theorem Endpoint.pisot (g : Endpoint n l t) : 1 < t⁻¹ ∧ IsIntegral ℤ t⁻¹ ∧
    (minpoly ℚ t⁻¹).natDegree = n+1 ∧
    ∀ z : ℂ, aeval z (minpoly ℚ t⁻¹) = 0 → z ≠ (t⁻¹:ℝ) → ‖z‖ < 1 := by
  refine ⟨one_lt_inv₀ g.pos |>.mpr g.small, ?_, (endpoint_degree g.size g.pos g.eq).2,
    fun z hz hne => lt_of_not_ge fun hh => hne (g.other _ hz hh)⟩
  exact ⟨_,(mask ℤ (canonical n l)).charpoly_monic,(canonical_shape n l).root g⟩

end Graviterra.Spectral

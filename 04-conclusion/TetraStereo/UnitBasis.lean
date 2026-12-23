module
public import TetraStereo.Incident
public import TetraStereo.Orthant

/-! # Graviterra · Index one supplies the signed lattice basis of the smooth classification
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Adapter
open Matrix Graviterra.EdgeIndex Graviterra.Criterion
open Graviterra.Normal (embed)

variable {A : Edge} {N : ℕ} {w : Fin 14 → Fin 4 → ℕ} {q : Fin 4 → ℕ}

/-- In index one, inverse incident coordinates are integral. Support in the
real orthant therefore gives an edge basis in the original signed lattice. -/
theorem basis_of_unit (r : Geometric N w q) (u : A.det.natAbs = 1) (s : Steps w q A) :
    ∃ E : (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ), Graviterra.Normal.SmoothAt w q E := by
  have unit : IsUnit A.det := Int.isUnit_iff_natAbs_eq.mpr u
  have sur : Function.Surjective A.mulVecLin := by
    intro y
    refine ⟨A⁻¹ *ᵥ y,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A unit,Matrix.one_mulVec]
  let B := LinearEquiv.ofBijective A.mulVecLin
    ⟨Matrix.mulVec_injective_of_det_ne_zero unit.ne_zero,sur⟩
  let E := B.symm.toAddEquiv
  have real (x : Fin 4 → ℕ) : edge A *ᵥ asReal (E (embed x)) = counts x := by
    have eq : A *ᵥ E (embed x) = embed x := B.apply_symm_apply _
    have cast (v : IntRow 4) : asReal (A *ᵥ v) = edge A *ᵥ asReal v :=
      funext fun i => RingHom.map_mulVec (Int.castRingHom ℝ) A v i
    rw [← cast,eq]
    ext i
    simp [asReal,embed,counts]
  have delta (x : Fin 4 → ℕ) :
      edge A *ᵥ (asReal (E (embed q)) - asReal (E (embed x))) = counts q - counts x := by
    rw [Matrix.mulVec_sub,real,real]
  have inj := Matrix.mulVec_injective_of_det_ne_zero (regular unit.ne_zero)
  obtain ⟨columns,support⟩ := support_of_edges r unit.ne_zero s
  refine ⟨E,(Normal.smooth_iff r).mpr ⟨?_,?_⟩⟩
  · intro x hx i
    obtain ⟨t,nt,eq⟩ := support x hx
    have sign := nt i
    rw [← inj ((delta x).trans eq.symm)] at sign
    change (0 : ℝ) ≤ (E (embed q) i : ℝ) - (E (embed x) i : ℝ) at sign
    exact_mod_cast sub_nonneg.mp sign
  intro i
  obtain ⟨k,hk⟩ := columns i
  have d := inj ((delta (w k)).trans (hk.trans (Matrix.mulVec_single_one _ _).symm))
  refine ⟨w k,Normal.mem_contact w q k,?_,?_⟩
  · have eq := congrFun d i
    simp only [Pi.sub_apply,Pi.single_eq_same,asReal] at eq
    have pos : (E (embed (w k)) i : ℝ) < E (embed q) i := by linarith
    exact_mod_cast pos
  intro j ne
  have eq := congrFun d j
  simp only [Pi.sub_apply,Pi.single_eq_of_ne ne,asReal] at eq
  exact_mod_cast (sub_eq_zero.mp eq).symm

#print axioms basis_of_unit
end Graviterra.Adapter

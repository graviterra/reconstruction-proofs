module
public import TetraStereo.Index
public import TetraStereo.Geometry
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section
/-! Graviterra · Simple-top index from integral edge matrices.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/

noncomputable section
open Matrix Set
namespace Graviterra.EdgeIndex
open Graviterra.FirstWin Graviterra.Height

abbrev IntRow (n : ℕ) := Fin n → ℤ
abbrev Edge := Matrix (Fin 4) (Fin 4) ℤ

def asReal {n : ℕ} (v : IntRow n) : Row n := fun i => (v i : ℝ)
def edge (A : Edge) : Sq 4 := A.map (Int.castRingHom ℝ)

/-- All original lattice points, expressed in the real edge coordinates. -/
def pregrid (A : Edge) : AddSubgroup Point :=
  (grid 4).comap (edge A).mulVecLin.toAddMonoidHom

variable {A : Edge} {P : Finset Point}

theorem grid_iff {n : ℕ} (x : Row n) : x ∈ grid n ↔ ∃ z : IntRow n, asReal z = x := by
  change x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) ↔ _
  rw [(Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ x]
  constructor
  · intro h
    have aux (i : Fin n) : ∃ z : ℤ, (z : ℝ) = x i := h i
    choose z hz using aux
    exact ⟨z,funext hz⟩
  · rintro ⟨z,rfl⟩ i
    exact ⟨z i,rfl⟩

theorem grid_projection (n : ℕ) : drop n '' (grid (n+1) : Set (Row (n+1))) =
    (grid n : Set (Row n)) := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨z,rfl⟩ := (grid_iff _).mp hw
    exact (grid_iff _).mpr ⟨fun i => z i.succ,rfl⟩
  · intro h
    obtain ⟨z,rfl⟩ := (grid_iff _).mp h
    let u : IntRow (n+1) := Fin.cons 0 z
    refine ⟨asReal u,(grid_iff _).mpr ⟨u,rfl⟩,?_⟩
    ext i
    change ((u i.succ : ℤ) : ℝ) = (z i : ℝ)
    simp [u]

private theorem asReal_inj {n : ℕ} : Function.Injective (@asReal n) := by
  intro u v e
  funext i
  have h : (u i : ℝ) = (v i : ℝ) := congrFun e i
  exact_mod_cast h

private theorem matrix_cast (A : Edge) (z : IntRow 4) :
    asReal (A *ᵥ z) = edge A *ᵥ asReal z := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom ℝ) A z i

theorem pregrid_iff (A : Edge) (x : Point) :
    x ∈ pregrid A ↔ ∃ z : IntRow 4, asReal z = edge A *ᵥ x := grid_iff _

theorem det_edge (A : Edge) : (edge A).det = (A.det : ℝ) :=
  (RingHom.map_det (Int.castRingHom ℝ) A).symm

theorem regular (h : A.det ≠ 0) : (edge A).det ≠ 0 := by
  rw [det_edge]
  exact_mod_cast h

theorem card_cosets (h : A.det ≠ 0) :
    Nat.card (IntRow 4 ⧸ A.mulVecLin.range) = A.det.natAbs := by
  let e := LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero h)
  have ee := Submodule.natAbs_det_equiv A.mulVecLin.range e
  change (LinearMap.det A.mulVecLin).natAbs = _ at ee
  rw [Matrix.det_mulVecLin] at ee
  exact ee.symm

private theorem asReal_sub (u v : IntRow 4) :
    asReal (u-v) = asReal u - asReal v := by ext i; simp [asReal]

/-- In fractional coordinates, equality of cosets becomes equality of
coordinatewise fractional parts. -/
theorem class_iff (h : A.det ≠ 0) {x y : Point} {u v : IntRow 4}
    (hx : asReal u = edge A *ᵥ x) (hy : asReal v = edge A *ᵥ y) :
    (Submodule.Quotient.mk u : IntRow 4 ⧸ A.mulVecLin.range) = Submodule.Quotient.mk v ↔
      part x = part y := by
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨z,hz⟩
    have e : asReal z = x-y := by
      apply Matrix.mulVec_injective_of_det_ne_zero (regular h)
      rw [← matrix_cast,show A *ᵥ z = u-v from hz,asReal_sub,hx,hy,Matrix.mulVec_sub]
    funext i
    exact Int.fract_eq_fract.mpr ⟨z i,congrFun e.symm i⟩
  intro e
  have ex (i) : ∃ z : ℤ, x i - y i = z := Int.fract_eq_fract.mp (congrFun e i)
  choose z hz using ex
  refine ⟨z,?_⟩
  apply asReal_inj
  rw [Matrix.mulVecLin_apply,matrix_cast,asReal_sub,hx,hy,
    show asReal z = x-y from (funext hz).symm,Matrix.mulVec_sub]

/-- Canonical fractional residues are a transversal of the integral
column lattice. This is the same class list used by the height argument. -/
theorem residue_equiv (h : A.det ≠ 0) (classes : AllClasses (pregrid A) P) :
    Nonempty (↥P ≃ (IntRow 4 ⧸ A.mulVecLin.range)) := by
  classical
  have rep (x : ↥P) : ∃ z : IntRow 4, asReal z = edge A *ᵥ x.val :=
    (pregrid_iff A _).mp ((classes _).mp x.property).1
  choose f hf using rep
  let g : ↥P → (IntRow 4 ⧸ A.mulVecLin.range) := fun x => Submodule.Quotient.mk (f x)
  refine ⟨Equiv.ofBijective g ⟨?_,?_⟩⟩
  · intro x y e
    have ep := (class_iff h (hf x) (hf y)).mp e
    rw [part_zero _ ((classes _).mp x.property).2,
        part_zero _ ((classes _).mp y.property).2] at ep
    exact Subtype.ext ep
  intro z
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have sur : Function.Surjective (edge A).mulVecLin :=
    LinearMap.surjective_of_injective (Matrix.mulVec_injective_of_det_ne_zero (regular h))
  obtain ⟨x,hx⟩ := sur (asReal u)
  have lx : x ∈ pregrid A := (pregrid_iff A x).mpr ⟨u,hx.symm⟩
  let w : IntRow 4 := fun i => ⌊x i⌋
  have lw : asReal w ∈ pregrid A := (pregrid_iff A _).mpr ⟨_,matrix_cast A w⟩
  have lp : part x ∈ pregrid A := (pregrid A).sub_mem lx lw
  let y : ↥P := ⟨part x,(classes _).mpr ⟨lp,part_box x⟩⟩
  refine ⟨y,(class_iff h (hf y) hx.symm).mpr ?_⟩
  exact part_zero _ (part_box x)

theorem residue_card (h : A.det ≠ 0) (classes : AllClasses (pregrid A) P) :
    P.card = A.det.natAbs := by
  obtain ⟨e⟩ := residue_equiv h classes
  simpa using (Nat.card_congr e).trans (card_cosets h)

end Graviterra.EdgeIndex

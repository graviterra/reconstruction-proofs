module
public import TetraStereo.Primal
public import TetraStereo.ResidueIndex
@[expose] public section
/-! Graviterra · Transporting the ordinary lattice to simple top coordinates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Adapter
open Matrix Graviterra.EdgeIndex Graviterra.Height Graviterra.Criterion
open Replication.FiniteBudget
open scoped Classical
set_option maxHeartbeats 1200000
variable {A : Edge} {N : ℕ} {w : Fin 14 → Fin 4 → ℕ} {q : Fin 4 → ℕ}


/-- The original integer point expressed in edge coordinates. -/
def pull (A : Edge) (x : Fin 4 → ℕ) : Point := (edge A)⁻¹ *ᵥ counts x

theorem apply_pull (reg : A.det ≠ 0) (x : Fin 4 → ℕ) :
    edge A *ᵥ pull A x = counts x := by
  rw [pull,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (regular reg)),
    Matrix.one_mulVec]

theorem pull_mem (reg : A.det ≠ 0) (x : Fin 4 → ℕ) : pull A x ∈ pregrid A := by
  exact (pregrid_iff A _).mpr ⟨fun j => x j,by rw [apply_pull reg];ext j; simp [counts,asReal]⟩

theorem integer_lattice (A : Edge) (v : Fin 4 → ℤ) :
    (fun j => (v j:ℝ)) ∈ pregrid A := by
  apply (pregrid_iff A _).mpr
  refine ⟨A *ᵥ v,?_⟩
  funext j
  exact RingHom.map_mulVec (Int.castRingHom ℝ) A v j

theorem class_sets (reg : A.det ≠ 0) :
    ∃ P H : Finset Point, AllClasses (pregrid A) P ∧
      (∀ u, u ∈ H ↔ u ∈ pregrid A ∧ Box u ∧ Integral u) := by
  let U := {u : Point | u ∈ pregrid A ∧ Box u}
  have rep (x : ↥U) : ∃ z : IntRow 4, asReal z = edge A *ᵥ x.val :=
    (pregrid_iff A _).mp x.property.1
  choose f hf using rep
  let g : ↥U → (IntRow 4 ⧸ A.mulVecLin.range) := fun x => Submodule.Quotient.mk (f x)
  have g_inj : Function.Injective g := by
    intro x y e
    have ep := (class_iff reg (hf x) (hf y)).mp e
    rw [part_zero _ x.property.2,part_zero _ y.property.2] at ep
    exact Subtype.ext ep
  have : Finite (IntRow 4 ⧸ A.mulVecLin.range) :=
    Nat.finite_of_card_ne_zero (by rw [card_cosets reg];omega)
  have finite : U.Finite := Finite.of_injective g g_inj
  refine ⟨finite.toFinset,finite.toFinset.filter Integral,?_,?_⟩
  · intro u
    exact finite.mem_toFinset
  intro u
  simp [U,and_assoc]

def contact_set (A : Edge) (w : Fin 14 → Fin 4 → ℕ) : Finset Point :=
  Finset.univ.image (fun i => pull A (w i))

theorem member (A : Edge) (w : Fin 14 → Fin 4 → ℕ) (u : Point) :
    u ∈ contact_set A w ↔ ∃ i, pull A (w i) = u := by
  simp [contact_set]

theorem vertices_iff (A : Edge) (w : Fin 14 → Fin 4 → ℕ) (q : Fin 4 → ℕ) (u : Point) :
    u ∈ vertices (contact_set A w) (pull A q) ↔ ∃ x ∈ D w q, pull A x = u := by
  have pz : pull A 0 = 0 := by
    rw [pull,show counts (0 : Fin 4 → ℕ) = 0 by ext i;simp [counts],Matrix.mulVec_zero]
  simp only [vertices,Finset.mem_insert,member]
  constructor
  · rintro (rfl|rfl|⟨i,rfl⟩)
    · exact ⟨0,Or.inl rfl,pz⟩
    · exact ⟨q,Or.inr (Or.inl rfl),rfl⟩
    exact ⟨w i,Or.inr (Or.inr ⟨i,rfl⟩),rfl⟩
  rintro ⟨x,(rfl|rfl|⟨i,rfl⟩),rfl⟩
  · exact Or.inl pz
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr ⟨i,rfl⟩)

end Graviterra.Adapter

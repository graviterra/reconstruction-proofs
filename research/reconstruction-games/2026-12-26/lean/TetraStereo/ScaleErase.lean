module
public import TetraStereo.ScaleFrame
public import TetraStereo.ContrastGrowth
/-! Graviterra · Simultaneous sharp contrast and law prescription. -/
open Matrix Filter Topology Finset Graviterra.Laws Graviterra.Absorption
open scoped Classical
@[expose] public noncomputable section
namespace Graviterra.Construction
variable {n : ℕ}
variable {k : ℕ}

/-- Coefficient of the first power of a in the four physical blocks. -/
def blocksAt (M : Mat k ℝ) (P R U V : Vec k ℝ) (s : ℝ) : Aux k ℝ :=
  let g := -R - s • V
  (M - vecMulVec P V - vecMulVec U g,P-s • U,g,s)

def translated (α a : ℝ) (w : Aux k ℝ) : Aux k ℝ :=
  (α • mask k ℝ + a • w.1,a • w.2.1,a • w.2.2.1,a * w.2.2.2)

theorem translated_reward (α a : ℝ) (w : Aux k ℝ) (i j : Index k) :
    reward (translated α a w) i j - α * (physical 0 i j:ℝ) = a * reward w i j := by
  simp [reward,translated,mask,physical,coarse]
  split <;> push_cast <;> ring

theorem scaled_erase (α a : ℝ) (ha : a ≠ 0) (M : Mat (n+1) ℝ) (P R x y : Vec (n+1) ℝ)
    (hx : 0 < x 0) (hy : 0 < y 0) (χ ψ : ℝ) (hP : P ⬝ᵥ x = 0) (hR : R ⬝ᵥ y = 0)
    (E : Mat (n+1) ℝ) (hE : E = α • mask (n+1) ℝ + a • M + vecMulVec P R)
    (hm : ∀ i, i ≠ 0 → M i i = 0) :
    ∃ F G : Vec (n+1) ℝ, Legal (mask (n+1) ℝ) (E + adjust F G (a^(n+2))) ∧
      -(F ⬝ᵥ x) = χ ∧ -(G ⬝ᵥ y) = ψ ∧
      (exposePoint ((E,F,G,a^(n+2)),x,y)).1 = translated α a (blocksAt M P (a^n • R)
        (Pi.single 0 (χ/x 0)) (Pi.single 0 (ψ/y 0)) (a^(n+1))) := by
  let F := force ((a/a^(n+2)) • P) χ x
  let G := force ((-a⁻¹) • R) ψ y
  refine ⟨F,G,?_,force_sum hx (by rw [smul_dotProduct,hP,smul_zero]) _,
    force_sum hy (by rw [smul_dotProduct,hR,smul_zero]) _,?_⟩
  · intro i j hz
    obtain ⟨rfl,hi⟩ := (mask_zero_iff _ _).mp hz
    rw [hE]
    simp [hm i hi,vecMulVec,adjust,F,G,force,Pi.single_apply,hi,hz]
    field_simp
    ring
  rw [hE]
  simp only [exposePoint,translated,blocksAt,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    simp [vecMulVec,adjust,F,G,force,pow_succ]
    field_simp
    ring
  · ext i
    simp [F,force,pow_succ]
    field_simp
  · ext i
    simp [G,force,pow_succ]
    field_simp
  · ring

end Graviterra.Construction


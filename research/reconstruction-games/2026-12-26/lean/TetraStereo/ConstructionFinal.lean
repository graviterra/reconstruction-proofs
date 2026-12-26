module
public import TetraStereo.ConstructionRoots

/-!
Graviterra • exact-size rational deterministic equalizers.
Here n counts the diagonal exceptions and each player has n + 1 actions.
-/
open Matrix Polynomial
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem exists_masked (α η : ℝ) (hn : 2 ≤ n) (hη : 0 < η) (ha : Irrational α)
    (p : ℚ[X]) (hp : p.Monic) (hd : p.natDegree = n+1)
    (hsa : p.Separable) (hroot : Polynomial.aeval α p = 0) :
    ∃ (B : Mat n ℚ) (x y : Vec n ℝ),
      (∀ i j, mask n ℝ i j = 0 → B i j = 0) ∧ Eligible x η ∧ Eligible y η ∧
      cast B *ᵥ y = α • (mask n ℝ *ᵥ y) ∧
      x ᵥ* cast B = α • (x ᵥ* mask n ℝ) := by
  obtain ⟨a,σ,hin,ha₀,heval,ht,hconj⟩ := root_data α ha p hp hd hsa hroot
  let δ := fun i : Fin n => a i.succ - (α:ℂ)
  obtain ⟨e,Z,he,hbal,hx⟩ := balanced_spectrum δ hn hη ht σ hconj
  have hall : ∀ j, ∃ v : Vec n ℂ, cmplx (realTable α e Z) *ᵥ v = a j • v ∧ v 0 ≠ 0 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [ha₀]; exact visible_alpha α e Z
    · obtain ⟨x,hx₁,hx₂⟩ := hx i
      simpa [δ] using visible_lift he α hx₁ hx₂
  let c := fun i : Fin (n+1) => -p.coeff i.val
  obtain ⟨ho,hf⟩ := real_spectral_model (realTable α e Z) a c hin
    (fun i => root_recurrence p hp hd (a i) (heval i)) hall
  exact approx_equalizers (lifted_mask he α Z hbal) ho (companion c) (companion_step c)
    hf α η (rightLaw n e) (leftLaw n e) (right_eligible he) (left_eligible he)
    (lifted_right α e Z) (lifted_left he α Z)


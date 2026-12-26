module
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section
noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI).
Rational pencils and deterministic recursive games. -/
namespace Graviterra.Absorption

def liftQ {ι : Type} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℚ →+* Matrix ι ι ℝ := (algebraMap ℚ ℝ).mapMatrix

@[simp] theorem liftQ_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (i j : ι) : liftQ A i j = (A i j : ℝ) := rfl

private theorem field_model {K : IntermediateField ℚ ℝ} [FiniteDimensional ℚ K]
    [Algebra.IsSeparable ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : Basis ι ℚ K) (a : K) :
    ∃ (T : Matrix ι ι ℚ) (v w : ι → ℝ), liftQ T *ᵥ v = (a : ℝ) • v ∧
      w ᵥ* liftQ T = (a : ℝ) • w ∧ w ⬝ᵥ v = 1 ∧ (∑ i, w i) ≠ 0 := by
  let T := Matrix.of fun i j => b.repr (a * b j) i
  let v : ι → ℝ := fun i => b.traceDual i
  let u : ι → ℝ := fun i => b i
  have h : (u ⬝ᵥ v) ≠ 0 := by
    have e : ∑ i, b i * b.traceDual i ≠ (0 : K) := by
      intro he
      apply_fun Algebra.trace ℚ K at he
      simp at he
    have he := (K.subtype.injective.ne e)
    simpa [dotProduct,u,v, map_sum] using! he
  have hT : ∀ i j, T i j = b.traceDual.repr (a * b.traceDual i) j := by
    intro i j
    change b.repr (a * b j) i = _
    rw [← b.traceDual_traceDual, Basis.traceDual_repr_apply, b.traceDual_traceDual,
      Basis.traceDual_repr_apply, Algebra.traceForm_apply, Algebra.traceForm_apply]
    congr 1
    ring
  refine ⟨T, v, (u ⬝ᵥ v)⁻¹ • u, ?_, ?_, ?_, ?_⟩
  · ext i
    have e := congrArg K.subtype (b.traceDual.sum_repr (a * b.traceDual i))
    simpa [mulVec, dotProduct, hT, v, map_sum, Algebra.smul_def] using! e
  · have hu : u ᵥ* liftQ T = (a : ℝ) • u := by
      ext j
      have e := congrArg K.subtype (b.sum_repr (a * b j))
      rw [show (u ᵥ* liftQ T) j = ∑ i, liftQ T i j * u i by simp [vecMul, dotProduct, mul_comm]]
      simpa [u, T, map_sum, Algebra.smul_def] using! e
    rw [smul_vecMul, hu, smul_comm]
  · rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h]
  · have e : ∑ i, b i ≠ (0 : K) := by
      intro he
      have q := Fintype.linearIndependent_iff.mp b.linearIndependent (fun _ => 1)
        (by simpa using! he) (Classical.arbitrary ι)
      exact one_ne_zero q
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    apply mul_ne_zero (inv_ne_zero h)
    simpa [u,map_sum] using! (K.subtype.injective.ne e)

theorem algebraic_model (α : ℝ) (ha : IsAlgebraic ℚ α) :
    ∃ d : ℕ, d = (minpoly ℚ α).natDegree ∧ 0 < d ∧
    ∃ (T : Matrix (Fin d) (Fin d) ℚ) (v w : Fin d → ℝ),
      liftQ T *ᵥ v = α • v ∧ w ᵥ* liftQ T = α • w ∧
      w ⬝ᵥ v = 1 ∧ (∑ i, w i) ≠ 0 := by
  have hi := ha.isIntegral
  let pb := IntermediateField.adjoin.powerBasis hi
  let := IntermediateField.adjoin.finiteDimensional hi
  have hp : 0 < pb.dim := pb.dim_pos
  let : Nonempty (Fin pb.dim) := ⟨⟨0, hp⟩⟩
  exact ⟨pb.dim, IntermediateField.adjoin.powerBasis_dim hi, hp,
    field_model pb.basis (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯)⟩

end Graviterra.Absorption


module
public import TetraStereo.AsymptoticExterior
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}


variable {K : IntermediateField ℚ ℝ} {y : I → ℝ}

omit [Fintype I] in
theorem full_basis (lin : LinearIndependent ℚ y)
    (sp : Submodule.span ℚ (Set.range y) = K.toSubalgebra.toSubmodule) :
    ∃ b : Basis I ℚ K, ∀ i, (b i:ℝ) = y i := by
  let e := LinearEquiv.ofEq _ _ sp
  refine ⟨(Basis.span lin).map e,fun i => ?_⟩
  rw [Basis.map_apply]
  exact Basis.coe_span_apply lin i

def gram (b : Basis I ℚ K) (F : K →ₗ[ℚ] ℚ) : Matrix I I ℚ :=
  Matrix.of fun i j => F (b i * b j)

theorem gram_nonzero (b : Basis I ℚ K) (F : K →ₗ[ℚ] ℚ) (ne : ∃ k, F (b k) ≠ 0) :
    IsUnit (gram b F) := by
  obtain ⟨k,hk⟩ := ne
  suffices ∀ x : I → ℚ, gram b F *ᵥ x = 0 → x = 0 by
    apply mulVec_injective_iff_isUnit.mp
    intro u v eq
    apply sub_eq_zero.mp
    exact this _ (by rw [mulVec_sub,eq,sub_self])
  intro x hx
  let z := ∑ j, x j • b j
  have a (i) : F (b i * z) = 0 := by
    have q := congrFun hx i
    simpa [z,gram,mulVec,dotProduct,mul_sum,mul_smul_comm,mul_comm] using q
  have zero (u : K) : F (u*z) = 0 := by
    rw [← b.sum_repr u,sum_mul,map_sum]
    exact sum_eq_zero fun i _ => by rw [smul_mul_assoc,map_smul,a,smul_zero]
  have ze : z = 0 := by
    by_contra e
    exact hk (by simpa [e] using zero (b k / z))
  exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent x ze)

theorem gram_int (b : Basis I ℚ K) :
    ∃ U : (I × I) → I → ℝ, ∃ d : ℝ, 0 < d ∧
      (∀ i j, evalR U (fun k => (b k:ℝ)) (i,j) = d*(b i:ℝ)*(b j:ℝ)) ∧
      ∀ p : I → ℤ, p ≠ 0 →
        1 ≤ |(Matrix.of fun i j => evalR U (fun k => (p k:ℝ)) (i,j)).det| := by
  let M (ij : I × I) (k : I) := b.repr (b ij.1 * b ij.2) k
  obtain ⟨d,hd,integer⟩ := clear (fun t : (I × I) × I => M t.1 t.2)
  let U (ij : I × I) (k : I) := (d:ℝ) * M ij k
  refine ⟨U,d,by positivity,fun i j => ?_,fun p ne => ?_⟩
  · have e := congrArg K.subtype (b.sum_repr (b i * b j))
    simp only [map_sum,map_mul,Algebra.smul_def] at e
    simp only [evalR,U,M,mul_assoc,← mul_sum]
    exact congrArg ((d:ℝ) * ·) e
  let F := b.constr ℚ fun i => (p i : ℚ)
  have nz : IsUnit (gram b F) := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    apply gram_nonzero
    refine ⟨k,?_⟩
    change p k ≠ 0 at hk
    simp [F,hk]
  have eq : (Matrix.of fun i j => evalR U (fun k => (p k:ℝ)) (i,j)) =
      (d:ℝ) • liftQ (gram b F) := by
    ext i j
    have t := congrArg F (b.sum_repr (b i * b j))
    simp only [map_sum,map_smul,smul_eq_mul] at t
    have ef (i) : F (b i) = p i := b.constr_basis ℚ _ _
    simp only [ef] at t
    simp only [of_apply,Matrix.smul_apply,smul_eq_mul,liftQ_apply,gram,← t]
    simp [evalR,U,M,mul_sum,mul_assoc]
  apply integral_det
  · rw [eq,isUnit_iff_isUnit_det,det_smul]
    exact ((isUnit_iff_ne_zero.mpr (by positivity : (d:ℝ) ≠ 0)).pow _).mul
      ((isUnit_iff_isUnit_det _).mp (nz.map liftQ))
  intro i j
  choose m hm using fun k => integer ((i,j),k)
  refine ⟨∑ k,m k*p k,?_⟩
  rw [of_apply,Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Int.cast_mul];exact congrArg (· * (p k:ℝ)) (hm k)


end Graviterra.Cost

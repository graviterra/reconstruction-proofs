module
public import TetraStereo.Binary
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
/-!
# Graviterra · Randomized certificate in an actual orthonormal eigenbasis
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open Finset
open scoped Classical RealInnerProductSpace
universe ev
variable {I : Type ev} [Fintype I] {n : ℕ}

theorem eigen_error (q p : Projection I) (v : Setting I)
    (eig : act q v.val = 0 ∨ act q v.val = v.val) :
    ∑ i, (act p v.val i - act q v.val i)^2 =
      bitProb v p (decide (act q v.val = 0)) := by
  rcases eig with z|one
  · simp [z,bitProb,response_sq]
  have ne : v.val ≠ 0 := by
    intro e
    have h := v.property
    simp [e] at h
  simp only [one,ne,decide_false,bitProb,Bool.false_eq_true,ite_false]
  simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,
    ← Finset.mul_sum,v.property,← response_sq]
  have e : ∑ i, act p v.val i * v.val i = response v p := by
    rw [response,quad_act]
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  rw [e]
  ring

theorem row_energy (p q : Projection I)
    (b : OrthonormalBasis I ℝ (EuclideanSpace ℝ I)) (i : I) :
    (∑ j, (p.val i j - q.val i j)^2) =
    ∑ j, (act p (b j) i - act q (b j) i)^2 := by
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 (fun j => p.val i j - q.val i j)
  change ∑ j, x j ^ 2 = _
  rw [← EuclideanSpace.real_norm_sq_eq,← b.sum_sq_inner_right]
  refine sum_congr rfl fun j _ => congrArg (· ^ 2 : ℝ → ℝ) ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ k, (p.val i k - q.val i k) * star (b j k)) =
    (∑ k, p.val i k * b j k) - ∑ k, q.val i k * b j k
  simp [sub_mul,Finset.sum_sub_distrib]

theorem eigen_test (q : Projection I) :
    ∃ v : I → Setting I,
      (∀ i j, (∑ k, (v j).val k * (v i).val k) = if i = j then 1 else 0) ∧
      (∀ i, act q (v i).val = 0 ∨ act q (v i).val = (v i).val) ∧
      ∀ p, discrepancy q p = ∑ i, bitProb (v i) p (decide (act q (v i).val = 0)) := by
  let A : Matrix I I ℝ := Matrix.of q.val
  have hA : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply,A,q.property.1 j i]
  let b := hA.eigenvectorBasis
  let v : I → Setting I := fun i => ⟨b i,by
    rw [← EuclideanSpace.real_norm_sq_eq,b.orthonormal.norm_eq_one]
    norm_num⟩
  have eig (i) : act q (v i).val = 0 ∨ act q (v i).val = (v i).val := by
    have e : act q (v i).val = hA.eigenvalues i • (v i).val := hA.mulVec_eigenvectorBasis i
    by_cases z : hA.eigenvalues i = 0
    · left
      rw [e,z,zero_smul]
    right
    apply smul_right_injective _ z
    change hA.eigenvalues i • (act q (v i).val) = _
    rw [← map_smul,← e,act_idempotent]
    exact e
  refine ⟨v,?_,eig,?_⟩
  · intro i j
    have e := b.inner_eq_ite i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at e
    simpa only [dotProduct,Pi.star_apply,star_trivial] using e
  intro p
  unfold discrepancy
  simp_rw [row_energy p q b]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun i _ => eigen_error q p (v i) (eig i))

theorem independent_mismatch (q : Fin n → Projection I) :
    ∃ v : Fin n → I → Setting I,
      (∀ t i j, (∑ k, (v t j).val k * (v t i).val k) = if i = j then 1 else 0) ∧
      (∀ t i, act (q t) (v t i).val = 0 ∨ act (q t) (v t i).val = (v t i).val) ∧
      ∀ p, (∏ t, discrepancy (q t) p) =
        ∑ a : Fin n → I, outcome (fun t => v t (a t)) p
          (fun t => decide (act (q t) (v t (a t)).val = 0)) := by
  choose v orth eig tot using fun t => eigen_test (q t)
  refine ⟨v,orth,eig,?_⟩
  intro p
  simp_rw [tot]
  rw [Fintype.prod_sum]
  rfl

theorem uniform_mismatch [Nonempty I] (q : Fin n → Projection I) :
    ∃ v : Fin n → I → Setting I,
      (∀ t i j, (∑ k, (v t j).val k * (v t i).val k) = if i = j then 1 else 0) ∧
      (∀ t i, act (q t) (v t i).val = 0 ∨ act (q t) (v t i).val = (v t i).val) ∧
      ∀ p, ((∑ a : Fin n → I, outcome (fun t => v t (a t)) p
          (fun t => decide (act (q t) (v t (a t)).val = 0))) /
          (Fintype.card (Fin n → I) : ℝ)) =
        ∏ t, discrepancy (q t) p / (Fintype.card I : ℝ) := by
  obtain ⟨v,hv,ev,e⟩ := independent_mismatch q
  refine ⟨v,hv,ev,fun p => ?_⟩
  rw [← e,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

#print axioms uniform_mismatch
#print axioms independent_mismatch
end Graviterra.TensorDetection.Law.Projection


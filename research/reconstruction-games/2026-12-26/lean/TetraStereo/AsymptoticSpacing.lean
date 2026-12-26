module
public import TetraStereo.AsymptoticPairing
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}


/-- Simultaneous spacing from a nondegenerate multiplication pairing.
The bound works for every translate of the real line, by differencing
two candidate integer points. -/
theorem spacing [Nonempty I] {K : IntermediateField ℚ ℝ} {y : I → ℝ}
    (hy : ∀ i, 0 < y i) (lin : LinearIndependent ℚ y)
    (sp : Submodule.span ℚ (Set.range y) = K.toSubalgebra.toSubmodule) :
    ∃ g : ℝ, 0 < g ∧ ∀ p : I → ℤ, p ≠ 0 →
      ∀ T E t : ℝ, 0 ≤ T → 0 ≤ E → (∀ i, |(p i:ℝ)| ≤ T) →
      (∀ i, |(p i:ℝ)-t*y i| ≤ E) → g ≤ E^(Fintype.card I-1)*T := by
  obtain ⟨b,hb⟩ := full_basis lin sp
  obtain ⟨U,a,_,rep,det⟩ := gram_int b
  let k := Fintype.card I-1
  have su : 0 < size U := one_pos.trans_le (size_one _)
  let q : ℝ := Fintype.card (Equiv.Perm I)
  have qp : 0 < q := by unfold q;positivity
  refine ⟨(q*((2*size U)^k*size U))⁻¹,by positivity,fun p ne T E t hp he big tiny => ?_⟩
  let A := Matrix.of fun i j => evalR U (fun k => (p k:ℝ)) (i,j)
  have bd (i j) : |A i j| ≤ size U*T := by
    simpa only [A,of_apply,mul_one] using growth U (fun k => (p k:ℝ)) zero_le_one hp
      (fun j => by rw [mul_one];exact big j) (i,j)
  have td (i j) : |A i j-(t*a)*y i*y j| ≤ size U*E := by
    have f := Capped.Peel.eval_near U (x:=fun k => (p k:ℝ)) (y:=t • y) he tiny (i,j)
    have r : evalR U y (i,j) = a*y i*y j := by simpa only [hb] using rep i j
    rw [Capped.Peel.eval_scale,r,show t*(a*y i*y j) = t*a*y i*y j by ring] at f
    exact f
  have h := (det p ne).trans (thin A y hy (t*a) (by positivity) (by positivity) bd td)
  apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
  apply h.trans
  unfold q k;apply le_of_eq;rw [←mul_assoc 2,mul_pow];ring


end Graviterra.Cost

module
public import TetraStereo.AsymptoticExpression
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open Module
open scoped IntermediateField
variable {J L : Type} [Fintype J] [DecidableEq I] [DecidableEq J]
variable {K : IntermediateField ℚ ℝ}

theorem resonance_iff (B : Basis L ℚ K) (Q : I → J → K)
    (l : List (I ⊕ J)) (hi : ∀ i, i ∈ l)
    (rows : List (J × L)) (hr : ∀ r, r ∈ rows) (b : I → ℝ) :
    resonance (fun i j => (Q i j:ℝ)) b ↔
    ∀ k : I ⊕ J, ∃ n : ℤ, (∑ i, (projected l rows (fun i j a => B.repr (Q i j) a)
      (fun a => B.repr 1 a) k i:ℝ)*b i) = n := by
  let G := columns l rows (fun i j a => B.repr (Q i j) a) (fun a => B.repr 1 a)
  let H := projected l rows (fun i j a => B.repr (Q i j) a) (fun a => B.repr 1 a)
  constructor
  · intro h k
    apply h (G k ∘ Sum.inl) (G k ∘ Sum.inr)
    apply (relation_iff B Q l hi rows hr (G k)).mpr
    exact ⟨fun i => if i = k then 1 else 0,by simp [ite_smul,G]⟩
  intro h u v hv
  obtain ⟨w,e⟩ := (relation_iff B Q l hi rows hr (Sum.elim u v)).mp hv
  have e' : u = ∑ k, w k • H k := by
    ext i
    have q := congrFun e (Sum.inl i)
    simpa only [Sum.elim_inl,Finset.sum_apply,Pi.smul_apply,H,projected] using q
  change u ∈ tests b
  rw [e']
  exact (tests b).sum_mem fun k _ => (tests b).smul_mem _ (h k)


end Graviterra.Transfer.IntegralKernel

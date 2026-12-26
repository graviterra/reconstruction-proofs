module
public import TetraStereo.AsymptoticCaption
public import TetraStereo.AsymptoticFit
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open scoped Classical IntermediateField
noncomputable section
variable {J : Type} [Fintype J] {r : ℝ}

open Poly
variable {X : Type} {F : Forms ℚ⟮r⟯ X}

theorem bounded_test (h : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯)
    (m : ℕ) {f : X → I → ℝ} (hf : ∀ i, F.Is fun x => f x i) :
    Test F (fun x => Bounded h A m (f x)) := by
  let V := splitMap h A
  let H := (caption h A).2
  let W i j := (A i j:ℝ)
  let v (x : X) := evalR V (f x)
  have hv (k) : F.Is fun x => v x k :=
    Forms.eval (A:=V) (fun i j => ((caption h A).1 i j).property) hf k
  have heq : Test F (fun x => evalR W (v x) = f x) := by
    simp only [funext_iff]
    exact Test.all fun i => Test.eq (Forms.eval (A:=W) (fun i j => (A i j).property) hv i)
      (hf i)
  refine (Test.box hf m).conj (heq.conj (Test.all fun k => ?_))
  have hg : F.Is fun x => ∑ j, (H k j:ℝ)*v x j :=
    Forms.total (f:=fun x j => (H k j:ℝ)*v x j) fun j => F.mul
      (IntermediateField.intCast_mem _ _) (hv j)
  exact Test.some_mem (window V (H k) m) (p:=fun x n => (∑ j, H k j * v x j) = n)
    (fun n _ => Test.eq hg (F.const (IntermediateField.intCast_mem _ _)))

def coreK (A : I → J → ℝ) (ha : ∀ i j, A i j ∈ ℚ⟮r⟯) (i : I) (j : J) : ℚ⟮r⟯ :=
  ⟨core A i j,by unfold core;split;exact ha _ _;simp⟩

/-- The last integer correction with the computed tests. -/
def FiniteFit (h : IsAlgebraic ℚ r) (A : I → J → ℝ) (ha : ∀ i j, A i j ∈ ℚ⟮r⟯)
    (M : ℕ) (b : I → ℝ) :=
  ∃ n : J → ℝ, (∀ j, ∃ k : ℕ, k ≤ M ∧ n j = k) ∧
    ∃ a : I → ℝ, Bounded h (coreK A ha) M a ∧ ∀ i, b i ≤ a i + evalR A n i

theorem fit_iff (h : IsAlgebraic ℚ r) (A : I → J → ℝ) (ha : ∀ i j, A i j ∈ ℚ⟮r⟯)
    (M : ℕ) (b : I → ℝ) : FiniteFit h A ha M b ↔ Fit A M b := by
  simp only [FiniteFit,bounded_iff];rfl

end

end Graviterra.Transfer.IntegralKernel

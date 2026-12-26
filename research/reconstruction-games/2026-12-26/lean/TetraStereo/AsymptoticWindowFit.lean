module
public import TetraStereo.AsymptoticLinearWindow
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open scoped Classical IntermediateField
noncomputable section
variable {J : Type} [Fintype J] {r : ℝ}

open Poly
variable {X : Type}

/-- Direct reduction of the computed correction to ordinary LPs.
The number of integer tests on the image is twice the column count. -/
theorem fit_test (h : IsAlgebraic ℚ r) {F : Forms ℚ⟮r⟯ X} {A : I → J → ℝ}
    (ha : ∀ i j, A i j ∈ ℚ⟮r⟯) (M : ℕ) {b : X → I → ℝ} (hb : ∀ i, F.Is fun x => b x i) :
    Test F (fun x => FiniteFit h A ha M (b x)) := by
  let C := coreK A ha
  let E := extend F J
  let G := extend (extend E I) I
  let v (z : ((X × (J → ℝ)) × (I → ℝ)) × (I → ℝ)) := z.1.2 - z.2
  have hv (i) : G.Is (fun z => v z i) :=
    Forms.sub (Forms.keep (E.coord i)) ((extend E I).coord i)
  have hn : Test E (fun z => ∀ j, ∃ k : ℕ, k ≤ M ∧ z.2 j = k) :=
    Test.naturals (f:=fun z : X × (J → ℝ) => z.2) (F.coord) M
  have ha' : Test G (fun z => Bounded h C M (v z)) :=
    bounded_test h C M hv
  have hr : Test G (fun z => ∀ i, b z.1.1.1 i ≤ v z i + evalR A z.1.1.2 i) := by
    refine Test.all fun i => Test.le (Forms.keep (Forms.keep (Forms.keep (hb i))))
      (G.add (hv i) ?_)
    exact Forms.keep (Forms.keep (Forms.eval (A:=A) ha (f:=fun z : X × (J → ℝ) => z.2) F.coord i))
  have q := Test.free (F:=E) (J:=I)
    (p:=fun z w => Bounded h C M w ∧
      ∀ i, b z.1 i ≤ w i + evalR A z.2 i) (ha'.conj hr)
  refine (hn.conj q).elim.iff fun x => ⟨fun ⟨n,_,hn,a,ha,hg⟩ => ⟨n,hn,a,ha,hg⟩,?_⟩
  rintro ⟨n,hn,a,ha,hg⟩
  refine ⟨n,fun j => ?_,hn,a,ha,hg⟩
  obtain ⟨k,_,e⟩ := hn j
  rw [e];positivity


end

end Graviterra.Transfer.IntegralKernel

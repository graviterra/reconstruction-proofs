module
public import TetraStereo.AsymptoticBound
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Poly
variable {K : IntermediateField ℚ ℝ} {X I J : Type}

open Transfer
variable {r : ℝ} [Fintype I] [Fintype J]

/-- The finite family of linear programs for the last integer correction. -/
theorem Test.fit (h : IsAlgebraic ℚ r) {F : Forms ℚ⟮r⟯ X} {A : I → J → ℝ}
    (ha : ∀ i j, A i j ∈ ℚ⟮r⟯) (M : ℕ) {b : X → I → ℝ} (hb : ∀ i, F.Is fun x => b x i) :
    Test F (fun x => Fit A M (b x)) := by
  have mc (i j) : core A i j ∈ ℚ⟮r⟯ := by unfold core;split;exact ha _ _;simp
  let C i j : ℚ⟮r⟯ := ⟨core A i j,mc i j⟩
  let E := extend F J
  let G := extend (extend E I) I
  let v (z : ((X × (J → ℝ)) × (I → ℝ)) × (I → ℝ)) := z.1.2 - z.2
  have hv (i) : G.Is (fun z => v z i) :=
    Forms.sub (Forms.keep (E.coord i)) ((extend E I).coord i)
  have hn : Test E (fun z => ∀ j, ∃ k : ℕ, k ≤ M ∧ z.2 j = k) :=
    Test.naturals (f:=fun z : X × (J → ℝ) => z.2) (F.coord) M
  have ha' : Test G (fun z => ((∀ i, |v z i| ≤ M) ∧ v z ∈ closure (lattice (core A)))) :=
    Test.image r h C M hv
  have hr : Test G (fun z => ∀ i, b z.1.1.1 i ≤ v z i + evalR A z.1.1.2 i) := by
    refine Test.all fun i => Test.le (Forms.keep (Forms.keep (Forms.keep (hb i))))
      (G.add (hv i) ?_)
    exact Forms.keep (Forms.keep (Forms.eval (A:=A) ha (f:=fun z : X × (J → ℝ) => z.2) F.coord i))
  have q := Test.free (F:=E) (J:=I)
    (p:=fun z w => ((∀ i, |w i| ≤ M) ∧ w ∈ closure (lattice (core A))) ∧
      ∀ i, b z.1 i ≤ w i + evalR A z.2 i) (ha'.conj hr)
  refine (hn.conj q).elim.iff fun x => ⟨fun ⟨n,_,hn,a,ha,hg⟩ => ⟨n,hn,a,ha,hg⟩,?_⟩
  rintro ⟨n,hn,a,ha,hg⟩
  refine ⟨n,fun j => ?_,hn,a,ha,hg⟩
  obtain ⟨k,_,e⟩ := hn j
  rw [e];positivity

end Graviterra.Poly

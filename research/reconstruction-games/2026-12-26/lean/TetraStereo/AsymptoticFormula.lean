module
public import TetraStereo.AsymptoticPoly
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Poly
variable {K : IntermediateField ℚ ℝ} {X I J : Type}

/-- A class of allowed affine functions of the free parameters. -/
structure Forms (K : IntermediateField ℚ ℝ) (X : Type) where
  Is : (X → ℝ) → Prop
  const : ∀ {a : ℝ}, a ∈ K → Is (fun _ => a)
  add : ∀ {f g}, Is f → Is g → Is (fun x => f x + g x)
  mul : ∀ {f a}, a ∈ K → Is f → Is (fun x => a * f x)

variable {F : Forms K X}

theorem Forms.mul' {f : X → ℝ} {a : ℝ} (ha : a ∈ K) (hf : F.Is f) :
    F.Is (fun x => f x * a) := by simpa [mul_comm] using F.mul ha hf

theorem Forms.sub {f g} (hf : F.Is f) (hg : F.Is g) :
    F.Is (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using F.add hf (F.mul (neg_mem (one_mem K)) hg)

theorem Forms.sum {f : I → X → ℝ} (s : Finset I) (hf : ∀ i ∈ s, F.Is (f i)) :
    F.Is (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using F.const (zero_mem K)
  | @insert a s no ih =>
    simp only [sum_insert no]
    exact F.add (hf a (mem_insert_self _ _)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem Forms.total [Fintype I] {f : X → I → ℝ} (hf : ∀ i, F.Is (fun x => f x i)) :
    F.Is (fun x => ∑ i, f x i) := Forms.sum (f:=fun i x => f x i) univ (fun i _ => hf i)

/-- Finite union of non-strict linear systems. The rows need not have
the same index set for each branch. -/
inductive Test (F : Forms K X) : (X → Prop) → Prop where
  | bot : Test F (fun _ => False)
  | alt {p q} : Test F p → Test F q → Test F (fun x => p x ∨ q x)
  | block {I : Type} [Fintype I] (f : X → I → ℝ) (hf : ∀ i, F.Is fun x => f x i) :
      Test F (fun x => ∀ i, f x i ≤ 0)

namespace Test

theorem iff {p q} (h : Test F p) (e : ∀ x, p x ↔ q x) : Test F q :=
  (funext fun x => propext (e x) : p = q) ▸ h

theorem trivial (F : Forms K X) : Test F (fun _ => True) := by
  simpa using Test.block (F:=F) (fun _ (_ : Unit) => (0:ℝ)) (fun _ => F.const (zero_mem K))

theorem pure (F : Forms K X) (p : Prop) : Test F (fun _ => p) := by
  by_cases h : p
  · simpa only [h] using trivial F
  simpa only [h] using (bot (F:=F))

theorem conj {p q} (h : Test F p) (g : Test F q) : Test F (fun x => p x ∧ q x) := by
  induction h with
  | bot => simpa using (bot (F:=F))
  | alt _ _ u v => simpa only [or_and_right] using u.alt v
  | @block I _ f hf =>
    induction g with
    | bot => simpa using (bot (F:=F))
    | alt _ _ u v => simpa only [and_or_left] using u.alt v
    | @block J _ d hd =>
      have ok : Test F (fun x => ∀ i : I ⊕ J, Sum.elim (f x) (d x) i ≤ 0) :=
        block (fun x => Sum.elim (f x) (d x)) (by rintro (i|j);exact hf i;exact hd j)
      simpa [Sum.forall] using ok

theorem some_mem (s : Finset I) {p : X → I → Prop}
    (h : ∀ i ∈ s, Test F (fun x => p x i)) : Test F (fun x => ∃ i ∈ s, p x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (bot (F:=F))
  | @insert i s _ ih =>
    simpa only [Finset.exists_mem_insert] using
      (h i (mem_insert_self _ _)).alt (ih fun j hj => h j (mem_insert_of_mem hj))

theorem all_mem (s : Finset I) {p : X → I → Prop}
    (h : ∀ i ∈ s, Test F (fun x => p x i)) : Test F (fun x => ∀ i ∈ s, p x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using trivial F
  | @insert i s _ ih =>
    simpa only [Finset.forall_mem_insert] using
      (h i (mem_insert_self _ _)).conj (ih fun j hj => h j (mem_insert_of_mem hj))

theorem all [Fintype I] {p : X → I → Prop}
    (h : ∀ i, Test F (fun x => p x i)) : Test F (fun x => ∀ i, p x i) := by
  simpa using all_mem (p:=p) univ (fun i _ => h i)

theorem le {f g} (hf : F.Is f) (hg : F.Is g) : Test F (fun x => f x ≤ g x) := by
  simpa only [sub_nonpos,forall_const] using
    block (F:=F) (fun x (_ : Unit) => f x - g x) (fun _ => Forms.sub hf hg)

theorem eq {f g} (hf : F.Is f) (hg : F.Is g) : Test F (fun x => f x = g x) :=
  ((le hf hg).conj (le hg hf)).iff fun _ => le_antisymm_iff.symm

end Test

end Graviterra.Poly

module
public import TetraStereo.ClosureProduct
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Pi

@[expose] public section
/-!
# Graviterra • The obstruction in a marked factor

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.History.Cell
open Graviterra.Capped Finset
open scoped Classical
variable {W Q J : Type} {k r : J → Q → ℕ} {b : Q → ℕ}

def SplitAt (C : Set W → Set W) (o : W) :=
  ∃ A : Set W, A.Finite ∧ A.Nonempty ∧ o ∈ C A ∧
    (∃ X Y, C X = X ∧ C Y = Y ∧ o ∉ X ∧ o ∉ Y ∧ A ⊆ X ∪ Y) ∧
    ∀ F, C F = F → o ∉ F → ∃ a ∈ A, a ∉ C (insert o F)

abbrev GoodBox (k r : J → Q → ℕ) (b : Q → ℕ) :=
  {T : Plan k r // Ready b T ∧ (region T).Nonempty}

def avoid (T : GoodBox k r b) : Set (Point k r) := (region T.val)ᶜ

variable (sizes : ∀ j, Sizes (k j) (r j))
include sizes

theorem generated_product :
    Generates (Mixed (inputs k r) b) (avoid (b := b)) := by
  intro A i
  rw [escape sizes]
  constructor
  · rintro ⟨T,ok,contains,out⟩
    exact ⟨⟨T,ok,⟨i,contains⟩⟩,fun _ h => out _ h,not_not.mpr contains⟩
  · rintro ⟨T,inc,out⟩
    exact ⟨_,T.property.1,not_not.mp out,fun _ h => inc h⟩

theorem unmarked (miss : ∀ j, ¬ Match (k j) (r j) b) :
    Coatomistic (Mixed (inputs k r) b) := by
  apply coatom (mixed_closed _ _) (generated_product sizes)
  intro T U h x hx xu
  have sub : region U.val ⊆ region T.val := Set.compl_subset_compl.mp h
  obtain ⟨u,hu⟩ := U.property.2
  apply hx
  intro j
  have localSub : Box (U.val j) ⊆ Box (T.val j) := by
    intro y hy
    have hy' : Function.update u j y ∈ region U.val := by
      intro l
      by_cases e : l = j
      · subst l;simpa
      · simpa [e] using hu l
    simpa using (sub hy') j
  exact incomparable (sizes j) (miss j) (U.property.1 j) (T.property.1 j)
    ⟨u j,hu j⟩ localSub (xu j)

omit sizes in
def act (j : J) (z : Tip (k j) (r j)) : Point k r :=
  Function.update (baseline k r) j (tip z)

omit sizes in
theorem fits {T : Plan k r} (base : baseline k r ∈ region T)
    (j : J) {U : Tests (k j) (r j)} {a : Label (k j) (r j)} (mem : a ∈ Box U) :
    Function.update (baseline k r) j a ∈ region (Function.update T j U) := by
  intro l
  by_cases eq : l = j
  · subst l;simpa
  · simpa [eq] using base l

omit sizes in
theorem swapReady {T : Plan k r} (ready : Ready b T)
    (j : J) {U : Tests (k j) (r j)} (full : Full b U) :
    Ready b (Function.update T j U) := by
  intro l
  by_cases eq : l = j
  · subst l;simpa
  · simpa [eq] using ready l

theorem marked_split [Fintype Q] (j : J) (matchj : Match (k j) (r j) b) :
    SplitAt (Mixed (inputs k r) b) (baseline k r) := by
  let o := baseline k r
  let C := Mixed (inputs k r) b
  let A := Set.range (act (k := k) (r := r) j)
  obtain ⟨v,w,diff⟩ := distinct (sizes j)
  have blocked {T : Plan k r} (ready : Ready b T) (contains : o ∈ region T) :
      ∃ z, T j = tests z :=
    center_box (fun q => (ready j q).trans (matchj q)) (contains j)
  have inside : o ∈ C A := by
    by_contra out
    obtain ⟨T,ready,mem,no⟩ := (escape sizes).mp out
    obtain ⟨z,eq⟩ := blocked ready mem
    have yes := fits mem j (sub_tip z)
    rw [← eq,Function.update_eq_self] at yes
    exact no _ ⟨z,rfl⟩ yes
  have closed := mixed_closed (inputs k r) b
  have cut {T : Plan k r} (ready : Ready b T) : C ((region T)ᶜ) = (region T)ᶜ := by
    apply Set.Subset.antisymm _ (closed.ext _)
    intro x hx mem
    exact (escape sizes).mpr ⟨T,ready,mem,fun _ h => h⟩ hx
  refine ⟨A,Set.finite_range _,⟨_,v,rfl⟩,inside,?_,?_⟩
  · obtain ⟨T,ready,mem,_⟩ := (escape sizes (x := o) (b := b) (A := ∅)).mp
      (by rw [closed.empty];simp)
    let R (z : Tip (k j) (r j)) := Function.update T j (tests z)
    have useR (z) : Ready b (R z) :=
      swapReady ready j (fun q => (ts_card z q).trans (matchj q).symm)
    have has (z) : o ∈ region (R z) := by
      have base := fits mem j (sub_center z)
      rw [show center (k j) (r j) = baseline k r j from rfl,Function.update_eq_self] at base
      exact base
    have one (a z) (h : act j a ∈ region (R z)) : a = z :=
      tip_unique (by simpa [act,R] using h j)
    refine ⟨_,_,cut (useR v),cut (useR w),not_not.mpr (has v),not_not.mpr (has w),?_⟩
    rintro _ ⟨a,rfl⟩
    by_cases h : act j a ∈ region (R v)
    · exact Or.inr (fun h' => diff ((one a v h).symm.trans (one a w h')))
    · exact Or.inl h
  · intro F fix miss
    obtain ⟨T,ready,mem,no⟩ := (escape sizes (x := o) (A := F) (b := b)).mp
      (by rw [fix];exact miss)
    obtain ⟨z,eq⟩ := blocked ready mem
    obtain ⟨U,sz,iso⟩ := isolated (sizes j) z
    have hot : tip z ∈ Box U := by simp [iso]
    refine ⟨_,⟨z,rfl⟩,(escape sizes).mpr
      ⟨_,swapReady ready j (fun q => (sz q).trans (matchj q).symm),fits mem j hot,?_⟩⟩
    intro x hx hx'
    have special : x j = tip z := by simpa [iso] using hx' j
    rcases hx with rfl|hx
    · simp [baseline,tip,center] at special
    apply no x hx
    intro l
    by_cases e : l = j
    · subst l;rw [special,eq];exact sub_tip _
    · simpa [e] using hx' l

end Graviterra.History.Cell

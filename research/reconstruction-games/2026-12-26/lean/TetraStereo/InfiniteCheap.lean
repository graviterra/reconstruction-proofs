module
public import TetraStereo.InfiniteSpectrum
/-! # Graviterra · A tower with a single loss on each unsafe column

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace Cheap
variable {G : Option I → Set I}

def harm (j : Option I) : Set I := {a | j = some a}

def above (m : ℕ) (G : Option I → Set I) (j : Option (Fin m ⊕ I)) : Set (Fin m ⊕ I) :=
  {a | match a with
    | .inl b => j ≠ some (.inl b)
    | .inr i => match j with
      | none => False
      | some (.inl _) => i ∈ G none
      | some (.inr c) => i ∈ G (some c)}

theorem disjoint (h : ∀ j, Disjoint (G j) (harm j)) :
    ∀ j, Disjoint (above m G j) (harm j) := by
  intro j
  apply Set.disjoint_left.mpr
  rintro (a|i) he rfl
  · exact he rfl
  · exact Set.disjoint_left.mp (h (some i)) he rfl

theorem layers [Fintype I] (h : Profile G harm univ p) (hm : 0 < m) :
    Profile (above m G) harm univ (m::p) := by
  let e : I ↪ Fin m ⊕ I := ⟨Sum.inr,Sum.inr_injective⟩
  let r : Option I → Option (Fin m ⊕ I) := fun j => some (j.elim (.inl ⟨0,hm⟩) .inr)
  have h₀ : remain (above m G) harm univ = univ.map e := by
    ext a
    rw [kept]
    rcases a with i|i
    · simp [e]
      exact ⟨none,by simp [above],by simp [harm,Harm]⟩
    · refine iff_of_true ⟨mem_univ _,?_⟩ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      rintro (_|j) hs
      · exact hs.elim
      · exact ⟨j,mem_univ _,rfl⟩
  have h₁ : (front (above m G) harm univ).card = m := by
    rw [front_eq,h₀,card_map,card_univ,card_univ]
    simp
  rw [←congrArg (fun n => n::p) h₁]
  refine Profile.step (p:=p) (S:=univ) (P:=above m G) (N:=harm) (by rw [←card_pos,h₁];exact hm) ?_
  rw [h₀]
  refine relay h e r (fun i j => ?_) (fun i j => ?_) ?_
  · cases j <;> rfl
  · cases j <;> simp [r,e,harm]
  · rintro (_|(a|j)) i hi
    · exact hi.elim
    · exact ⟨none,hi,by simp [harm,e]⟩
    · exact ⟨some j,hi,by simp [harm,e]⟩

variable [Fintype I]

def sharp (G : Option I → Set I) (p : List ℕ) :=
  ∀ l T Y, Allowed l p T Y → ∃ x : Option I → ℕ,
    x none + Y = T ∧ (∑ i, x (some i)) = Y ∧
    ∀ a, 1 ≤ ∑ j, (x j:ℝ)*rowGap G harm l a j

theorem balance {s u : ℕ} (hm : 0 < m) (h : s ≤ m*u) :
    ∃ z : Fin m → ℕ, (∑ i, z i) = s ∧ ∀ i, z i ≤ u := by
  obtain ⟨z,he,hu,_⟩ := slots hm (r:=1) (m:=s) (q:=u) (by simpa using h)
  exact ⟨fun i => z i 0,he 0,fun i => by simpa using hu i⟩

theorem prepend (h : sharp G p) (hm : 0 < m) : sharp (above m G) (m::p) := by
  intro l T Y H
  obtain ⟨hle,Z,u,ok,hloss,hmargin⟩ := H
  obtain ⟨x,hx,hx',hw⟩ := h l Y Z ok
  obtain ⟨z,hz,hz'⟩ := balance hm (s:=x none) (u:=u) (by omega)
  let y : Option (Fin m ⊕ I) → ℕ
    | none => T-Y
    | some (.inl i) => z i
    | some (.inr j) => x (some j)
  refine ⟨y,Nat.sub_add_cancel hle,?_,?_⟩
  · rw [Fintype.sum_sum_type];simpa only [y,hz,hx'] using hx
  intro a
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  cases a with
  | inl i =>
    have e (j : Fin m) :
        (z j:ℝ) * rowGap (above m G) harm l (Sum.inl i) (some (Sum.inl j)) =
          z j - (if i=j then (l+1:ℝ)*z i else 0) := by
      by_cases h : i=j
      · subst j; simp [rowGap,above,harm];ring
      · simp [rowGap,above,h,Ne.symm h]
    simp only [y,e,sum_sub_distrib]
    simp [above,rowGap,←Nat.cast_sum,hz,hx']
    have b := (Nat.mul_le_mul_left (l+1) (hz' i))
    suffices HH : 1+(l+1:ℝ)*z i ≤ (T-Y:ℕ) + ((x none:ℝ) + Z) by linarith
    exact_mod_cast (show 1+(l+1)*z i ≤ (T-Y)+(x none+Z) by omega)
  | inr i =>
    have e (j : Fin m) :
        rowGap (above m G) harm l (Sum.inr i) (some (Sum.inl j)) = rowGap G harm l i none := by
      simp [rowGap,above,harm]
    have e' (j : I) :
        rowGap (above m G) harm l (Sum.inr i) (some (Sum.inr j)) = rowGap G harm l i (some j) := by
      simp [rowGap,above,harm]
    have H := hw i
    rw [Fintype.sum_option] at H
    simp only [y,e,e',←sum_mul,←Nat.cast_sum,hz]
    simpa [rowGap,above,harm] using H

end Cheap
end Graviterra.Capped.Depth

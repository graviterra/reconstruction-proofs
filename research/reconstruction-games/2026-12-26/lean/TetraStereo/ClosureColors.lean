module
public import TetraStereo.ClosurePrice

@[expose] public section
/-!
# Graviterra • The exact table count for the designated requests

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Finset
open scoped Classical

variable {P J : Type} {K : Set (Set P)} {T : ℕ}

def Coloring (K : Set (Set P)) (color : P → J) :=
  ∀ X, Forbidden K X → ∀ j, ¬ X ⊆ {i | color i = j}

def Serves {D : J → Type} [∀ j, Fintype (D j)]
    (s : ∀ j, Label K → D j → ℝ) (T : ℕ) [Fintype P] :=
  (∀ j, Models (C K) (s j)) ∧ ∀ i, ∃ j, ¬ Win (s j) (.inl i) (rivals K) T

variable [Fintype P]

theorem color_iff (cx : Complex K) :
    (∃ color : P → J, Coloring K color) ↔
      ∃ X : J → Set P, (∀ j, X j ∈ K) ∧ ∀ i, ∃ j, i ∈ X j := by
  constructor
  · rintro ⟨col,h⟩
    refine ⟨fun j => {i | col i = j},?_,fun i => ⟨col i,rfl⟩⟩
    intro j
    by_contra out
    obtain ⟨g,sub⟩ := nonface cx out
    rcases g.property.2.2 with ⟨X,bad,eq⟩|⟨i,_,eq⟩
    · rw [eq] at sub
      exact h X bad j ((Set.image_subset_image_iff (Option.some_injective _)).mp sub)
    · obtain ⟨_,_,no⟩ := sub (show none ∈ g.val by simp [eq])
      contradiction
  · rintro ⟨X,good,all⟩
    choose col hc using all
    refine ⟨col,fun Y bad j sub => bad.2.1 (cx.down ?_ (good j))⟩
    intro i hi
    exact (show col i = j from sub hi) ▸ hc i

theorem designated (cx : Complex K) (ht : 2 ≤ T) :
    (∃ (D : J → Type) (_ : ∀ j, Fintype (D j)) (s : ∀ j, Label K → D j → ℝ),
      Serves s T) ↔ ∃ color : P → J, Coloring K color := by
  rw [color_iff cx]
  constructor
  · rintro ⟨D,_,s,model,all⟩
    refine ⟨fun j => Late (s j),fun j => necessary cx (model j),?_⟩
    intro i
    obtain ⟨j,h⟩ := all i
    refine ⟨j,?_⟩
    rintro ⟨x,le,good⟩
    exact h ⟨x,le.trans ht,good⟩
  · rintro ⟨X,good,all⟩
    let t (j : J) (i : P) : ℕ := if i ∈ X j then T else 0
    have ok (j : J) : allowed K (t j) := by
      have pos : 0 < T := by omega
      have eq : {i | 0 < t j i} = X j := by ext i;by_cases h : i ∈ X j <;> simp [h,t,pos]
      unfold allowed;rw [eq];exact good j
    choose s model first _ _ using fun j => fixed_orders (ok j)
    refine ⟨fun _ => Inc K,fun _ => inferInstance,s,model,?_⟩
    intro i
    obtain ⟨j,h⟩ := all i
    refine ⟨j,fun win => ?_⟩
    have le := (first j i T).mp win
    simp [t,h] at le

end Graviterra.Cycles

module
public import TetraStereo.InfiniteClassification
/-! # Graviterra · The actual copoints have the prescribed deletion profile

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace PolesLift
variable {V : Type} [Fintype I] [Fintype J] [Nonempty J] [Fintype V]
variable {z : V}

theorem realized [DecidableEq V] (h : Profile P N univ p) (v : I → V) (hv : Function.Injective v)
    (X H : J → Set V) (hX : ∀ a j, v a ∈ X j ↔ a ∈ P j)
    (hH : ∀ a j, v a ∈ H j ↔ a ∉ N j) (c : Compatible z X H) :
    Implements (menu X H) z v P N ∧
    Profile (wins (menu X H) z (Set.range v)) (losses (menu X H) z (Set.range v)) univ p := by
  let e : I ↪ Set.range v := ⟨fun i => ⟨v i,i,rfl⟩,fun _ _ q => hv (congrArg Subtype.val q)⟩
  have ee : (univ : Finset (Set.range v)) = univ.map e := by
    ext a
    obtain ⟨a,i,rfl⟩ := a
    exact iff_of_true (mem_univ _) (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  let r := fun j => (⟨X j,menu_poles c j⟩ : Poles (menu X H) z)
  have hn (a : I) (j : J) (t : Poles (menu X H) z) (ht : t.val = X j) :
      e a ∈ losses (menu X H) z (Set.range v) t ↔ a ∈ N j := by
    change v a ∉ menu X H (insert z t.val) ↔ _
    rw [ht,menu_enlarged c,hH,not_not]
  refine ⟨fits c v P N hX hH,?_⟩
  rw [ee]
  refine relay h e r hX (fun i j => hn _ _ _ rfl) ?_
  intro t i hi
  obtain ⟨j,hj⟩ := (menu_exact c t.val).mp t.property
  change v i ∈ t.val at hi
  rw [hj] at hi
  exact ⟨j,(hX i j).mp hi,fun a => hn _ _ _ hj⟩

theorem native (h : Profile P N univ p) (disj : ∀ e, Disjoint (P e) (N e))
    (anti : ∀ e f, P e ⊆ P f → P f ⊆ P e)
    (bridge : ∀ e f, Disjoint (P e) (N f) → N f ⊆ N e) :
    ∃ C, Implements C (none : Option I) some P N ∧
      Profile (wins C none (Set.range some)) (losses C none (Set.range some)) univ p := by
  let X (e : J) := some '' P e
  let H (e : J) := {a : Option I | ∀ d, a = some d → d ∉ N e}
  have hX (a e) : some a ∈ X e ↔ a ∈ P e := by simp [X]
  have hH (a e) : some a ∈ H e ↔ a ∉ N e := by simp [H]
  refine ⟨menu X H,?_⟩
  apply realized (z:=none) h some (by intro a b; exact Option.some.inj) X H hX hH
  constructor
  · intro e
    simp [X]
  · intro e
    simp [H]
  · rintro e _ ⟨a,ha,rfl⟩
    exact (hH a e).mpr (Set.disjoint_left.mp (disj e) ha)
  · intro e f h
    exact Set.image_mono (anti e f (fun a ha => (hX a f).mp (h ((hX a e).mpr ha))))
  · intro e f h z hz d eq
    have hd : Disjoint (P e) (N f) :=
      Set.disjoint_left.mpr fun a ha => (hH a f).mp (h ((hX a e).mpr ha))
    exact fun hN => hz d eq (bridge e f hd hN)

theorem auxiliary (h : Profile P N univ p) (disj : ∀ e, Disjoint (P e) (N e)) :
    ∃ C, Implements C (none : Option (I ⊕ J)) (some ∘ Sum.inl) P N ∧
      Profile (wins C none (Set.range (some ∘ Sum.inl)))
        (losses C none (Set.range (some ∘ Sum.inl))) univ p := by
  let v (a : I) : Option (I ⊕ J) := some (.inl a)
  let t (e : J) : Option (I ⊕ J) := some (.inr e)
  let X (e : J) := insert (t e) (v '' P e)
  let H (e : J) := insert none (insert (t e) (v '' (N e)ᶜ))
  have hX (a e) : v a ∈ X e ↔ a ∈ P e := by simp [X,v,t]
  have hH (a e) : v a ∈ H e ↔ a ∉ N e := by simp [H,v,t]
  refine ⟨menu X H,?_⟩
  apply realized (z:=none) h v (by intro a b e;simpa [v] using e) X H hX hH
  constructor
  · intro e
    simp [X,v,t]
  · intro e
    exact Set.mem_insert _ _
  · rintro e _ (eq|⟨a,ha,rfl⟩)
    · exact Or.inr (Or.inl eq)
    exact (hH a e).mpr (Set.disjoint_left.mp (disj e) ha)
  · intro e f h
    have p : t e ∈ X f := h (Set.mem_insert _ _)
    have : e = f := by simpa [X,v,t] using p
    subst f
    exact Set.Subset.rfl
  · intro e f h
    have p : t e ∈ H f := h (Set.mem_insert _ _)
    have : e = f := by simpa [H,v,t] using p
    subst f
    exact Set.Subset.rfl

end PolesLift
end Graviterra.Capped.Depth

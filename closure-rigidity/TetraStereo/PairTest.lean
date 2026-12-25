module
public import TetraStereo.Sections
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-!
# Graviterra · Testing compatibility on two sections

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The ground set can be infinite. A finite relation records which original
sections are covered by each enlarged section. If any incidence is missing,
a pair replacement increases the relation while preserving the cover.
-/

namespace Graviterra.Rigidity
open Graviterra.Filtration
variable {V : Type} {C : Set V → Set V} {i : V} {A X Y : Set V}

private theorem cover_pair (hx : i ∉ C X) (hy : i ∉ C Y) :
    Covers C i (X ∪ Y) 2 := by
  refine ⟨fun p => if p = 0 then X else Y, ?_, ?_⟩
  · intro p
    change i ∉ C (if p = 0 then X else Y)
    split
    · exact hx
    · exact hy
  · rintro a (ha | ha)
    · exact ⟨0, by simpa using ha⟩
    · exact ⟨1, by simpa using ha⟩

private theorem join_le (cl : Closed C) (sub : X ⊆ C (insert i Y)) :
    C (insert i X) ⊆ C (insert i Y) := by
  have h : insert i X ⊆ C (insert i Y) :=
    Set.insert_subset (cl.2.1 _ (Set.mem_insert _ _)) sub
  have u := cl.2.2.1 _ _ h
  rw [cl.2.2.2] at u
  exact u

/-- Testing a cover of length two suffices at every finite budget.
Neither finiteness of the ground set nor anti-exchange is required. -/
theorem amplify (cl : Closed C) (h : PairTest C) (i : V) (A : Set V)
    (n : ℕ) (cov : Covers C i A n) : Compatible C i A n := by
  classical
  obtain ⟨X₀, avoid₀, covers₀⟩ := cov
  let H (X : Fin n → Set V) (p : Fin n) := C (insert i (X p))
  let R (X : Fin n → Set V) (p : Fin n) := {q | X₀ q ⊆ H X p}
  let S : Set (Fin n → Set (Fin n)) :=
    {B | ∃ X, (∀ p, i ∉ C (X p)) ∧ (∀ a ∈ A, ∃ p, a ∈ X p) ∧
      (∀ p, X₀ p ⊆ H X p) ∧ R X = B}
  have diag₀ : ∀ p, X₀ p ⊆ H X₀ p := fun _ _ hx => cl.2.1 _ (Or.inr hx)
  obtain ⟨B, ⟨X, avoid, covers, diag, rfl⟩, maximal⟩ :=
    S.toFinite.exists_maximal ⟨R X₀, X₀, avoid₀, covers₀, diag₀, rfl⟩
  refine ⟨X, avoid, covers, ?_⟩
  intro p a ha
  by_contra missed
  obtain ⟨q, aq⟩ := covers₀ a ha
  have ne : q ≠ p := by
    rintro rfl
    exact missed (diag _ aq)
  obtain ⟨Z, safe, union, both⟩ := h i _ (cover_pair (avoid p) (avoid q))
  let Y (r : Fin n) := if r = p then Z 0 else if r = q then Z 1 else X r
  have yp : Y p = Z 0 := by simp [Y]
  have yq : Y q = Z 1 := by simp [Y, ne]
  have remnant {b : V} (hb : b ∈ X p ∪ X q) : ∃ r, b ∈ Y r := by
    obtain ⟨k,hk⟩ := union b hb
    rcases (show k = 0 ∨ k = 1 by omega) with e|e
    · exact ⟨p, by rw [yp, ← e]; exact hk⟩
    · exact ⟨q, by rw [yq, ← e]; exact hk⟩
  have inc : H X ≤ H Y := by
    intro r
    unfold H
    by_cases ep : r = p
    · subst r
      rw [yp]
      exact join_le cl (fun _ hb => both 0 (Or.inl hb))
    by_cases eq : r = q
    · subst r
      rw [yq]
      exact join_le cl (fun _ hb => both 1 (Or.inr hb))
    simp [Y, ep, eq]
  have ok : R Y ∈ S := by
    refine ⟨Y, ?_, ?_, fun r => (diag r).trans (inc r), rfl⟩
    · intro r
      unfold Y
      split
      · exact safe 0
      split
      · exact safe 1
      exact avoid r
    · intro b hb
      obtain ⟨r, hr⟩ := covers b hb
      by_cases ep : r = p
      · subst r
        exact remnant (Or.inl hr)
      by_cases eq : r = q
      · subst r
        exact remnant (Or.inr hr)
      exact ⟨r, by simpa [Y, ep, eq] using hr⟩
  have incR : R X ≤ R Y := by
    intro r k sub
    exact Set.Subset.trans sub (inc r)
  have fresh : q ∈ R Y p := by
    change X₀ q ⊆ C (insert i (Y p))
    rw [yp]
    exact (diag q).trans (join_le cl (fun _ hb => both 0 (Or.inr hb)))
  exact missed (maximal ok incR p fresh aq)

/-- A maximal closed set omitting the distinguished label. -/
def Copoint (C : Set V → Set V) (i : V) (X : Set V) : Prop :=
  C X = X ∧ i ∉ X ∧ ∀ Y, X ⊆ Y → i ∉ C Y → Y ⊆ X

/-- The pair test restricted to maximal avoiding sets. -/
def CopointTest (C : Set V → Set V) : Prop :=
  ∀ i : V, ∀ X Y : Set V, Copoint C i X → Copoint C i Y → X ≠ Y →
    ∃ Z W, Copoint C i Z ∧ Copoint C i W ∧ X ∪ Y ⊆ Z ∪ W ∧
      X ∪ Y ⊆ C (insert i Z) ∧ X ∪ Y ⊆ C (insert i W)

/-- Each closed set can be separated from any outside element by a maximal
proper closed set. This is the intersection-of-coatoms condition. -/
def Coatomistic (C : Set V → Set V) : Prop :=
  ∀ X : Set V, C X = X → ∀ i, i ∉ X →
    ∃ Z : Set V, X ⊆ Z ∧ i ∉ Z ∧ C Z = Z ∧
      ∀ j, j ∉ Z → C (insert j Z) = Set.univ

theorem extend_copoint [Fintype V] (cl : Closed C) (miss : i ∉ C X) :
    ∃ Z, X ⊆ Z ∧ Copoint C i Z := by
  classical
  let S : Set (Set V) := {W | X ⊆ W ∧ i ∉ C W}
  obtain ⟨Z,⟨sub,hz⟩,maximal⟩ := S.toFinite.exists_maximal ⟨X, Set.Subset.rfl,miss⟩
  have max (Y : Set V) (inc : Z ⊆ Y) (avoid : i ∉ C Y) : Y ⊆ Z :=
    maximal (show Y ∈ S from ⟨sub.trans inc, avoid⟩) inc
  have zz : C Z = Z := Set.Subset.antisymm
    (max (C Z) (cl.2.1 Z) (by rw [cl.2.2.2]; exact hz)) (cl.2.1 Z)
  exact ⟨Z,sub,zz,fun hi => hz (cl.2.1 Z hi),max⟩

private theorem union_of_two {Z : Fin 2 → Set V}
    (all : ∀ a ∈ A, ∃ p, a ∈ Z p) :
    A ⊆ Z 0 ∪ Z 1 := by
  intro a ha
  obtain ⟨p,hp⟩ := all a ha
  rcases (show p = 0 ∨ p = 1 by omega) with e|e
  · exact Or.inl (e ▸ hp)
  · exact Or.inr (e ▸ hp)

/-- Only pairs of distinct copoints need to be tested. Both replacement
sections can themselves be taken to be copoints. -/
theorem pair_iff_copoints [Fintype V] (cl : Closed C) :
    PairTest C ↔ CopointTest C := by
  constructor
  · intro test i X Y hx hy _
    have mx : i ∉ C X := by rw [hx.1]; exact hx.2.1
    have my : i ∉ C Y := by rw [hy.1]; exact hy.2.1
    obtain ⟨F,safe,cover,hull⟩ := test i _ (cover_pair mx my)
    obtain ⟨Z,sz,hz⟩ := extend_copoint cl (safe 0)
    obtain ⟨W,sw,hw⟩ := extend_copoint cl (safe 1)
    exact ⟨Z,W,hz,hw,(union_of_two cover).trans (Set.union_subset_union sz sw),
      (hull 0).trans (cl.2.2.1 _ _ (Set.insert_subset_insert sz)),
      (hull 1).trans (cl.2.2.1 _ _ (Set.insert_subset_insert sw))⟩
  · rintro test i A ⟨F,safe,cover⟩
    obtain ⟨X,sx,hx⟩ := extend_copoint cl (safe 0)
    obtain ⟨Y,sy,hy⟩ := extend_copoint cl (safe 1)
    have sub : A ⊆ X ∪ Y := (union_of_two cover).trans (Set.union_subset_union sx sy)
    by_cases e : X = Y
    · subst Y
      rw [Set.union_self] at sub
      exact ⟨fun _ => X,fun _ => by rw [hx.1]; exact hx.2.1,
        fun _ ha => ⟨0,sub ha⟩,fun _ _ ha => cl.2.1 _ (Or.inr (sub ha))⟩
    obtain ⟨Z,W,hz,hw,cov,cz,cw⟩ := test i X Y hx hy e
    refine ⟨fun p => if p = 0 then Z else W,?_,?_,?_⟩
    · intro p
      by_cases hp : p = 0
      · simpa [hp,hz.1] using hz.2.1
      · simpa [hp,hw.1] using hw.2.1
    · intro a ha
      rcases cov (sub ha) with u|u
      · exact ⟨0, by simpa using u⟩
      · exact ⟨1, by simpa using u⟩
    · intro p
      by_cases hp : p = 0
      · simpa [hp] using sub.trans cz
      · simpa [hp] using sub.trans cw

/-- Every maximal union of `n` avoiding sections is a union of `n` copoints
having the same carrier. Repetition is allowed. Equivalently, it suffices to
keep only the maximal sets covered by `n` sections. -/
def MaximalTest (C : Set V → Set V) (n : ℕ) : Prop :=
  ∀ i U, Maximal (fun A => Covers C i A n) U →
    ∃ X : Fin n → Set V, (∀ p, Copoint C i (X p)) ∧ U = ⋃ p, X p ∧
      ∀ p q, C (insert i (X p)) = C (insert i (X q))

theorem maximal_iff_compatible [Fintype V] (cl : Closed C) (n : ℕ) :
    MaximalTest C n ↔ ∀ i A, Covers C i A n → Compatible C i A n := by
  classical
  constructor
  · intro test i A cov
    let S : Set (Set V) := {B | A ⊆ B ∧ Covers C i B n}
    obtain ⟨U,⟨inc,hU⟩,maxU⟩ :=
      S.toFinite.exists_maximal ⟨A,Set.Subset.rfl,cov⟩
    have maximal : Maximal (fun B => Covers C i B n) U :=
      ⟨hU, fun _ hc le => maxU ⟨inc.trans le, hc⟩ le⟩
    obtain ⟨X,cp,eq,same⟩ := test i U maximal
    rw [eq] at inc
    refine ⟨X,?_,fun _ ha => Set.mem_iUnion.mp (inc ha),?_⟩
    · intro p
      rw [(cp p).1]
      exact (cp p).2.1
    · intro p a ha
      obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (inc ha)
      rw [same p q]
      exact cl.2.1 _ (Or.inr hq)
  · intro h i U maxU
    obtain ⟨F,safe,cover,carrier⟩ := h i U maxU.1
    choose X sub cp using fun p => extend_copoint cl (safe p)
    have cv : Covers C i (⋃ p, X p) n := by
      refine ⟨X,?_,fun _ ha => Set.mem_iUnion.mp ha⟩
      intro p
      rw [(cp p).1]
      exact (cp p).2.1
    have inc : U ⊆ ⋃ p, X p := by
      intro a ha
      obtain ⟨p,hp⟩ := cover a ha
      exact Set.mem_iUnion.mpr ⟨p,sub p hp⟩
    have rev := maxU.2 cv inc
    have le (p q : Fin n) : C (insert i (X p)) ⊆ C (insert i (X q)) := by
      apply join_le cl
      exact ((Set.subset_iUnion X p).trans rev).trans ((carrier q).trans
        (cl.2.2.1 _ _ (Set.insert_subset_insert (sub q))))
    exact ⟨X,cp,Set.Subset.antisymm inc rev,fun p q => Set.Subset.antisymm (le p q) (le q p)⟩

/-- It suffices to examine maximal unions of two avoiding sections. -/
theorem pair_iff_maximal [Fintype V] (cl : Closed C) :
    PairTest C ↔ MaximalTest C 2 :=
  (maximal_iff_compatible cl 2).symm

/-- Equal-carrier representations at two imply them at every budget. -/
theorem maximal_two_iff_all [Fintype V] (cl : Closed C) :
    MaximalTest C 2 ↔ ∀ n, MaximalTest C n :=
  ⟨fun h n => (maximal_iff_compatible cl n).2
    (fun i A => amplify cl ((pair_iff_maximal cl).2 h) i A n),fun h => h 2⟩

/-- A maximal proper separator gives compatibility with every target set. -/
theorem coatomistic_compatible (cl : Closed C) (h : Coatomistic C)
    {n : ℕ} (cov : Covers C i A n) : Compatible C i A n := by
  classical
  obtain ⟨X,safe,cover⟩ := cov
  choose Z inc miss closed top using fun p => h (C (X p)) (cl.2.2.2 _) i (safe p)
  refine ⟨Z,fun p => by rw [closed]; exact miss p,?_,?_⟩
  · intro a ha
    obtain ⟨p,mem⟩ := cover a ha
    exact ⟨p,inc p (cl.2.1 _ mem)⟩
  · intro p
    rw [top p i (miss p)]
    exact Set.subset_univ _

theorem coatomistic_pair (cl : Closed C) (h : Coatomistic C) : PairTest C :=
  fun _ _ cov => coatomistic_compatible cl h cov

/-! ### A rigid example requiring genuine replacement

The implications are 0 → {1,2} and {1,2,3} → 0. The set {1,2} is maximal
among closed sets omitting 0, but adding 0 does not give 3. Nevertheless the
pair {1,3}, {2,3} suffices to cover every possible rival of 0 compatibly.
-/

def four (S : Set (Fin 4)) : Set (Fin 4) :=
  {x | x ∈ S ∨ (0 ∈ S ∧ x ≠ 3) ∨ (1 ∈ S ∧ 2 ∈ S ∧ 3 ∈ S)}

theorem four_closed : Closed four := by
  refine ⟨by ext; simp [four],fun _ _ ha => Or.inl ha,?_,?_⟩
  · intro S T h x hx
    rcases hx with hx | ⟨h₀,ne⟩ | ⟨h₁,h₂,h₃⟩
    · exact Or.inl (h hx)
    · exact Or.inr (Or.inl ⟨h h₀,ne⟩)
    · exact Or.inr (Or.inr ⟨h h₁,h h₂,h h₃⟩)
  · intro S
    ext x
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [four] <;> tauto

theorem four_pair : PairTest four := by
  let Y (i : Fin 4) (p : Fin 2) : Set (Fin 4) :=
    {x | x ≠ i ∧ (x ≠ 0 ∨ i = 3) ∧ (i ≠ 0 ∨ x ≠ if p = 0 then 1 else 2)}
  have safe : ∀ i p, i ∉ four (Y i p) := by
    intro i p
    by_cases hp : p = 0 <;> simp [four,Y,hp] <;> omega
  have carrier : ∀ i p x, x ∈ four (insert i (Y i p)) := by
    intro i p x
    by_cases hp : p = 0 <;> simp [four,Y,hp] <;> omega
  have cover : ∀ i x, i ∉ four {x} → ∃ p, x ∈ Y i p := by
    simp only [four,Y,Set.mem_ofPred_eq,Set.mem_singleton_iff]
    decide
  rintro i A ⟨X,avoid,cov⟩
  refine ⟨Y i,safe i,?_,fun p x _ => carrier i p x⟩
  intro x hx
  obtain ⟨p,hp⟩ := cov x hx
  exact cover i x (fun hi => avoid p
    (four_closed.2.2.1 _ _ (Set.singleton_subset_iff.mpr hp) hi))

theorem four_not_coatomistic : ¬ Coatomistic four := by
  intro h
  have fixed : four {1,2} = {1,2} := by ext; simp [four]
  obtain ⟨Z,inc,miss,closed,top⟩ := h _ fixed 0 (by simp)
  have hm : 3 ∉ Z := by
    intro hz
    apply miss
    rw [← closed]
    exact Or.inr (Or.inr ⟨inc (by simp), inc (by simp), hz⟩)
  have incl : 3 ∈ four (insert 0 Z) := by rw [top 0 miss]; trivial
  simp [four,hm] at incl

theorem pair_strictly_weaker :
    ∃ C : Set (Fin 4) → Set (Fin 4), Closed C ∧ PairTest C ∧ ¬ Coatomistic C :=
  ⟨four,four_closed,four_pair,four_not_coatomistic⟩

/-- Even two copoints at the same target can have different carriers.
The first copoint must be replaced to obtain compatibility with the union. -/
theorem four_replacement :
    PairTest four ∧ Copoint four 0 {1,2} ∧ Copoint four 0 {1,3} ∧
    3 ∉ four (insert 0 {1,2}) ∧ 3 ∈ four (insert 0 {1,3}) := by
  refine ⟨four_pair,⟨by ext; simp [four],by simp,?_⟩,
    ⟨by ext; simp [four],by simp,?_⟩,by simp [four],by simp [four]⟩
  · intro Y sub avoid x hx
    have h₀ : 0 ∉ Y := fun hy => avoid (Or.inl hy)
    have h₃ : 3 ∉ Y := fun hy =>
      avoid (Or.inr (Or.inr ⟨sub (by simp),sub (by simp),hy⟩))
    have ne₀ : x ≠ 0 := fun e => h₀ (e ▸ hx)
    have ne₃ : x ≠ 3 := fun e => h₃ (e ▸ hx)
    simp
    omega
  · intro Y sub avoid x hx
    have h₀ : 0 ∉ Y := fun hy => avoid (Or.inl hy)
    have h₂ : 2 ∉ Y := fun hy =>
      avoid (Or.inr (Or.inr ⟨sub (by simp),hy,sub (by simp)⟩))
    have ne₀ : x ≠ 0 := fun e => h₀ (e ▸ hx)
    have ne₂ : x ≠ 2 := fun e => h₂ (e ▸ hx)
    simp
    omega

#print axioms amplify
#print axioms pair_iff_copoints
#print axioms pair_iff_maximal
#print axioms maximal_two_iff_all
#print axioms coatomistic_compatible
#print axioms coatomistic_pair
#print axioms pair_strictly_weaker
#print axioms four_replacement
end Graviterra.Rigidity

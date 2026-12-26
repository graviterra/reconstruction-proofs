module
public import TetraStereo.ClosureMenu
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Graviterra • Observable histories through a fixed context

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The domain of observation is any initial segment of positive times,
including the entire positive ray. A certificate is required only for
a newly necessary copoint. Hidden labels are called guards.
-/

noncomputable section
namespace Graviterra.History
open Graviterra.Capped Finset
open scoped Classical
variable {V E G D : Type}

def join (U : E → Set V) (s : Finset E) : Set V := {x | ∃ e ∈ s, x ∈ U e}

theorem join_insert (U : E → Set V) (s : Finset E) (e : E) :
    join U (insert e s) = join U s ∪ U e := by
  ext a
  simp [join,or_comm]

theorem join_mono (U : E → Set V) {s t : Finset E} (h : s ⊆ t) : join U s ⊆ join U t := by
  rintro a ⟨e,he,ha⟩
  exact ⟨e,h he,ha⟩

theorem join_image (U : E → Set V) (f : D → E) (s : Finset D) :
    join U (s.image f) = join (U ∘ f) s := by
  ext a
  simp [join]

/-- Times outside the domain are immaterial. -/
structure Series (V : Type) where
  live : ℕ → Prop
  C : ℕ → Set V → Set V
  pos : ∀ {n}, live n → 0 < n
  down : ∀ {m n}, live n → 0 < m → m ≤ n → live m
  closed : ∀ {n}, live n → Closed (C n)
  nested : ∀ {m n F}, live m → live n → m ≤ n → C m F = F → C n F = F

variable {S : Series V} {U : E → Set V} {M : E → Set G} {n : ℕ} {F : Set V}

def Legal (M : E → Set G) (s : Finset E) := ∀ g, g ∈ join M s

/-- The visible and hidden incidence arrays realize precisely these closures.
For each target, a visible set is beaten iff a short union separates the
target while covering every visible rival and every hidden label. -/
def Realizes (S : Series V) (U : E → Set V) (M : E → Set G) : Prop :=
  ∀ n, S.live n → ∀ (A : Set V) (a : V), a ∉ S.C n A ↔
    ∃ s : Finset E, s.card ≤ n ∧ Legal M s ∧ A ⊆ join U s ∧ a ∉ join U s

def Allowed (S : Series V) (B : Set V) : Prop :=
  ∀ n, S.live n → S.live (n+1) → ∀ F, S.C n F = F → S.C (n+1) (F ∪ B) = F ∪ B

def Fresh (S : Series V) (n : ℕ) (F : Set V) : Prop :=
  ¬ ∃ m, n = m+1 ∧ S.live m ∧ ∃ T B, S.C m T = T ∧ Allowed S B ∧ F = T ∪ B

def Birth (S : Series V) (n : ℕ) (F : Set V) :=
  S.live n ∧ (∃ i, Pole (S.C n) i F) ∧ Fresh S n F

abbrev Event (S : Series V) := {p : ℕ × Set V // Birth S p.1 p.2}

def time (p : Event S) := p.val.1
def traceSet (p : Event S) := p.val.2

abbrev Pos (S : Series V) := Σ p : Event S, Fin (time p)
abbrev Pick (S : Series V) := ∀ p : Event S, Fin (time p)
abbrev Extra (S : Series V) := {B : Set V // Allowed S B}

def certificate (p : Event S) : Finset (Pos S) := univ.image (Sigma.mk p)

theorem certificate_card (p : Event S) : (certificate p).card = time p := by
  have inj : Function.Injective (fun i : Fin (time p) => (⟨p,i⟩ : Pos S)) := by
    intro i j h
    simpa using h
  simp [certificate,card_image_of_injective _ inj]

theorem mem_cert (p : Event S) (j : Fin (time p)) :
    (⟨p,j⟩ : Pos S) ∈ certificate p :=
  mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem empty_allowed (S : Series V) : Allowed S ∅ := by
  intro n hn hs F hF
  rw [Set.union_empty]
  exact S.nested hn hs (by omega) hF

theorem time_le {p q : Event S} (eq : traceSet p = traceSet q) : time p ≤ time q := by
  by_contra! h
  have hp : S.live (time p) := p.property.1
  have hq := q.property.1
  have pos : 0 < time q := S.pos hq
  obtain ⟨i,hi⟩ := q.property.2.1
  have live : S.live (time p - 1) := S.down hp (by omega) (by omega)
  apply p.property.2.2
  refine ⟨time p - 1,show time p = time p - 1 + 1 by omega,live,traceSet q,∅,?_,
    empty_allowed S,?_⟩
  · exact S.nested hq live (show time q ≤ time p - 1 by omega) hi.1
  · rw [Set.union_empty]
    exact eq

theorem finite_events [Finite V] (S : Series V) : Finite (Event S) := by
  refine Finite.of_injective traceSet ?_
  intro p q eq
  exact Subtype.ext (Prod.ext (le_antisymm (time_le eq) (time_le eq.symm)) eq)

theorem legal_cut (model : Realizes S U M) (hn : S.live n)
    {s : Finset E} (size : s.card ≤ n) (h : Legal M s) :
    S.C n (join U s) = join U s := by
  refine Set.Subset.antisymm ?_ ((S.closed hn).ext _)
  intro a ha
  by_contra miss
  exact (model n hn _ a).mpr ⟨s,size,h,Set.Subset.rfl,miss⟩ ha

theorem allowed (model : Realizes S U M) (e : E) : Allowed S (U e) := by
  intro n hn hs F hF
  refine Set.Subset.antisymm ?_ ((S.closed hs).ext _)
  intro a ha
  by_contra miss
  have out : a ∉ S.C n F := by rw [hF]; exact fun x => miss (Or.inl x)
  obtain ⟨s,size,h,sub,exclude⟩ := (model n hn F a).mp out
  apply (model (n+1) hs _ a).mpr _ ha
  refine ⟨insert e s,(card_insert_le _ _).trans (Nat.succ_le_succ size),?_,?_,?_⟩
  · exact fun g => join_mono M (subset_insert _ _) (h g)
  · rw [join_insert]
    exact Set.union_subset_union sub Set.Subset.rfl
  · rw [join_insert]
    exact fun h => h.elim exclude (fun x => miss (Or.inr x))

theorem required (model : Realizes S U M) (p : Event S) :
    ∃ s : Finset E, s.card ≤ time p ∧ Legal M s ∧ join U s = traceSet p := by
  obtain ⟨i,hi⟩ := p.property.2.1
  have out : i ∉ S.C (time p) (traceSet p) := by
    unfold time traceSet
    rw [hi.1]
    exact hi.2.1
  obtain ⟨s,size,h,sub,exclude⟩ := (model _ p.property.1 _ i).mp out
  exact ⟨s,size,h,Set.Subset.antisymm
    (hi.2.2 _ sub (legal_cut model p.property.1 size h) exclude) sub⟩

theorem grow {n : ℕ} (hn : S.live n) (hF : S.C n F = F)
    (U : E → Set V) (ok : ∀ e, Allowed S (U e))
    (s : Finset E) (live : S.live (n + s.card)) :
    S.C (n+s.card) (F ∪ join U s) = F ∪ join U s := by
  induction s using Finset.induction_on with
  | empty => simpa [join] using hF
  | @insert e s he ih =>
    rw [card_insert_of_notMem he,← Nat.add_assoc] at live
    rw [card_insert_of_notMem he,← Nat.add_assoc,join_insert,← Set.union_assoc]
    have pos := S.pos hn
    have prior : S.live (n+s.card) := S.down live (by omega) (by omega)
    exact ok e _ prior live _ (ih prior)

/-- To verify a presentation it suffices to check legality and the births. -/
theorem sufficient [Finite V]
    (sound : ∀ n, S.live n → ∀ s : Finset E, s.card ≤ n → Legal M s →
      S.C n (join U s) = join U s)
    (births : ∀ p : Event S, ∃ s : Finset E,
      s.card ≤ time p ∧ Legal M s ∧ join U s = traceSet p)
    (extras : ∀ B, Allowed S B → ∃ e, U e = B) : Realizes S U M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn A a
    constructor
    · intro miss
      obtain ⟨Y,sub⟩ := extend (C := S.C n) ⟨S.C n A,(S.closed hn).idem A⟩ miss
      have ay := Y.property.2.1
      have inc : A ⊆ Y.val := ((S.closed hn).ext A).trans sub
      by_cases fresh : Fresh S n Y.val
      · let p : Event S := ⟨(n,Y.val), hn,⟨a,Y.property⟩,fresh⟩
        obtain ⟨s,size,h,eq⟩ := births p
        exact ⟨s,size,h,eq.symm ▸ inc,eq.symm ▸ ay⟩
      unfold Fresh at fresh
      obtain ⟨m,eq,live,T,B,fix,ok,uni⟩ := not_not.mp fresh
      rw [uni] at inc ay
      have out : a ∉ S.C m T := by rw [fix]; exact fun x => ay (Or.inl x)
      obtain ⟨s,size,h,st,sa⟩ := (ih m (by omega) live T a).mp out
      obtain ⟨e,he⟩ := extras B ok
      refine ⟨insert e s, (card_insert_le _ _).trans (by omega), ?_, ?_, ?_⟩
      · exact fun g => join_mono M (subset_insert _ _) (h g)
      · rw [join_insert,he]
        exact inc.trans (Set.union_subset_union st Set.Subset.rfl)
      · rw [join_insert,he]
        exact fun h => h.elim sa (fun x => ay (Or.inr x))
    · rintro ⟨s,size,h,sub,out⟩ ha
      have mem := (S.closed hn).mono sub ha
      rw [sound n hn s size h] at mem
      exact out mem

def Split (S : Series V) (U : Pos S → Set V) : Prop :=
  (∀ d, Allowed S (U d)) ∧ ∀ p, join U (certificate p) = traceSet p

def Meets (γ : G → Pick S) (s : Finset (Pos S)) := ∀ g, ∃ p, (⟨p,γ g p⟩ : Pos S) ∈ s

/-- Each bad set of positions must miss at least one tuple of choices. -/
def Boxes (U : Pos S → Set V) (γ : G → Pick S) : Prop :=
  ∀ s : Finset (Pos S), S.live s.card → S.C s.card (join U s) ≠ join U s →
    ∃ g, ∀ p, (⟨p,γ g p⟩ : Pos S) ∉ s

def All (U : Pos S → Set V) : Pos S ⊕ Extra S → Set V := Sum.elim U Subtype.val

def which (γ : G → Pick S) : Pos S ⊕ Extra S → Set G :=
  Sum.elim (fun d => {g | d = ⟨d.1,γ g d.1⟩}) (fun _ => ∅)

theorem legal_iff (γ : G → Pick S) (s : Finset (Pos S ⊕ Extra S)) :
    Legal (which γ) s ↔ Meets γ s.toLeft := by
  constructor
  · intro h g
    obtain ⟨d,mem,hit⟩ := h g
    rcases d with d|d
    · have eq : d = ⟨d.1,γ g d.1⟩ := hit
      exact ⟨d.1,mem_toLeft.mpr (eq ▸ mem)⟩
    · exact False.elim hit
  · intro h g
    obtain ⟨p,hp⟩ := h g
    exact ⟨.inl ⟨p,γ g p⟩,mem_toLeft.mp hp,rfl⟩

theorem all_union (U : Pos S → Set V) (s : Finset (Pos S ⊕ Extra S)) :
    join (All U) s = join U s.toLeft ∪ join Subtype.val s.toRight := by
  ext a
  constructor
  · rintro ⟨d,h,ha⟩
    rcases d with p|e
    · exact Or.inl ⟨p,mem_toLeft.mpr h,ha⟩
    · exact Or.inr ⟨e,mem_toRight.mpr h,ha⟩
  · rintro (⟨p,h,ha⟩|⟨e,h,ha⟩)
    · exact ⟨.inl p,mem_toLeft.mp h,ha⟩
    · exact ⟨.inr e,mem_toRight.mp h,ha⟩

theorem generate [Finite V] [Nonempty G] {U : Pos S → Set V} {γ : G → Pick S}
    (split : Split S U) (boxes : Boxes U γ) : Realizes S (All U) (which γ) := by
  apply sufficient
  · intro n hn s size h
    have hits := (legal_iff _ _).mp h
    obtain ⟨g⟩ := ‹Nonempty G›
    obtain ⟨p,hp⟩ := hits g
    have prior : S.live s.toLeft.card :=
      S.down hn (card_pos.mpr ⟨_,hp⟩) (card_toLeft_le.trans size)
    have legal : S.C s.toLeft.card (join U s.toLeft) = join U s.toLeft := by
      by_contra bad
      obtain ⟨g',miss⟩ := boxes _ prior bad
      obtain ⟨q,hq⟩ := hits g'
      exact miss q hq
    have sum : s.toLeft.card + s.toRight.card = s.card := card_toLeft_add_card_toRight
    have total := S.down hn ((S.pos prior).trans_le (Nat.le_add_right _ _))
      (show s.toLeft.card + s.toRight.card ≤ n by omega)
    rw [all_union]
    exact S.nested total hn (by omega)
      (grow prior legal Subtype.val (fun e : Extra S => e.property) s.toRight total)
  · intro p
    refine ⟨(certificate p).disjSum ∅, by simp [certificate_card],?_,?_⟩
    · rw [legal_iff, toLeft_disjSum]
      exact fun g => ⟨p,mem_cert _ _⟩
    · rw [all_union, toLeft_disjSum,toRight_disjSum]
      have null : join (fun e : Extra S => e.val) ∅ = ∅ := by ext; simp [join]
      rw [null,Set.union_empty]
      exact split.2 p
  · exact fun B ok => ⟨.inr ⟨B,ok⟩,rfl⟩

theorem full_boxes {U : Pos S → Set V} (split : Split S U) :
    Boxes U (id : Pick S → Pick S) := by
  intro s hs bad
  by_contra! h
  have complete : ∃ p, certificate p ⊆ s := by
    by_contra! no
    have chooseSlot (p : Event S) : ∃ j : Fin (time p), (⟨p,j⟩ : Pos S) ∉ s := by
      obtain ⟨d,mem,out⟩ := not_subset.mp (no p)
      obtain ⟨j,_,rfl⟩ := mem_image.mp mem
      exact ⟨j,out⟩
    choose f hf using chooseSlot
    obtain ⟨p,hit⟩ := h f
    exact hf p hit
  obtain ⟨p,sub⟩ := complete
  obtain ⟨i,pole⟩ := p.property.2.1
  have live : S.live (time p) := p.property.1
  have eq : time p + (s \ certificate p).card = s.card := by
    rw [← certificate_card]
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have cut : S.C (time p) (join U (certificate p)) = join U (certificate p) := by
    rw [split.2]
    exact pole.1
  have extended := grow live cut U split.1 (s \ certificate p) (eq.symm ▸ hs)
  have decomp : join U (certificate p) ∪ join U (s \ certificate p) = join U s := by
    apply Set.Subset.antisymm
    · exact Set.union_subset (join_mono _ sub) (join_mono _ sdiff_subset)
    · rintro a ⟨d,hd,ha⟩
      by_cases h : d ∈ certificate p
      · exact Or.inl ⟨d,h,ha⟩
      · exact Or.inr ⟨d,mem_sdiff.mpr ⟨hd,h⟩,ha⟩
  rw [eq,decomp] at extended
  exact bad extended

theorem pad (s : Finset E) (ne : s.Nonempty) (hn : s.card ≤ n) :
    ∃ f : Fin n → E, univ.image f = s := by
  obtain ⟨e,he⟩ := ne
  let f (i : Fin n) := if h : i.val < s.card then (s.equivFin.symm ⟨i.val,h⟩).val else e
  refine ⟨f,?_⟩
  ext a
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    unfold f
    split
    · exact Subtype.property _
    · exact he
  · intro h
    let j := s.equivFin ⟨a,h⟩
    refine mem_image.mpr ⟨j.castLE hn,mem_univ _,?_⟩
    simp [f,j]

theorem positioned (model : Realizes S U M) (okay : Nonempty G ∨ ∃ d, U d = ∅)
    (p : Event S) : ∃ f : Fin (time p) → E,
      Legal M (univ.image f) ∧ join U (univ.image f) = traceSet p := by
  obtain ⟨s,size,h,eq⟩ := required model p
  rcases s.eq_empty_or_nonempty with empty|ne
  · subst s
    rcases okay with H | ⟨d,hd⟩
    · obtain ⟨g⟩ := H
      obtain ⟨e,mem,_⟩ := h g
      simp at mem
    · refine ⟨fun _ => d,?_,?_⟩
      · exact fun g => join_mono M (empty_subset _) (h g)
      · rw [← eq]
        ext a
        simp [join,hd]
  · obtain ⟨f,ef⟩ := pad s ne size
    exact ⟨f,by rw [ef]; exact h, by rw [ef]; exact eq⟩

theorem extract (model : Realizes S U M) (okay : Nonempty G ∨ ∃ d, U d = ∅) :
    ∃ B : Pos S → Set V, Split S B ∧ ∃ γ : G → Pick S, Boxes B γ := by
  choose f hf eq using positioned model okay
  let layer (d : Pos S) := f d.1 d.2
  have choices (g : G) (p : Event S) : ∃ i, g ∈ M (f p i) := by
    obtain ⟨e,mem,hg⟩ := hf p g
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact ⟨i,hg⟩
  choose γ hγ using choices
  refine ⟨U ∘ layer,⟨fun d => allowed model (layer d),?_⟩,γ,?_⟩
  · intro p
    rw [← join_image,certificate,image_image]
    exact eq p
  · intro s live bad
    by_contra! hits
    have law : Legal M (s.image layer) := by
      intro g
      obtain ⟨p,mem⟩ := hits g
      exact ⟨f p (γ g p),mem_image.mpr ⟨_,mem,rfl⟩,hγ g p⟩
    have h := legal_cut model live card_image_le law
    rw [join_image] at h
    exact bad h

/-- Exact guard-cost test for any positive number of available guards, on finite
or infinite horizons. Duplicate guard tuples need not be distinguished. -/
theorem boxes_iff [Finite V] [Nonempty G] (S : Series V) :
    (∃ (E : Type) (_ : Finite E) (U : E → Set V) (M : E → Set G), Realizes S U M) ↔
      ∃ B : Pos S → Set V, Split S B ∧ ∃ γ : G → Pick S, Boxes B γ := by
  constructor
  · rintro ⟨E,_,U,M,model⟩
    exact extract model (Or.inl ‹_›)
  · rintro ⟨B,split,γ,boxes⟩
    let _ := finite_events S
    let _ : Fintype (Event S) := Fintype.ofFinite _
    let _ : Fintype V := Fintype.ofFinite _
    exact ⟨Pos S ⊕ Extra S,inferInstance,All B,which γ,generate split boxes⟩

/-- Unconstrained guard count. Only births need an admissible splitting. -/
theorem inverse [Finite V] (S : Series V) :
    (∃ (E G : Type) (_ : Finite E) (_ : Finite G) (_ : Nonempty G)
      (U : E → Set V) (M : E → Set G), Realizes S U M) ↔
      ∃ B : Pos S → Set V, Split S B := by
  constructor
  · rintro ⟨E,G,_,_,g,U,M,model⟩
    obtain ⟨B,split,_⟩ := extract model (Or.inl g)
    exact ⟨B,split⟩
  · rintro ⟨B,split⟩
    let _ := finite_events S
    let _ : Fintype (Event S) := Fintype.ofFinite _
    let _ : Fintype V := Fintype.ofFinite _
    let _ : Nonempty (Pick S) := ⟨fun p => ⟨0,S.pos p.property.1⟩⟩
    exact ⟨Pos S ⊕ Extra S,Pick S,inferInstance,inferInstance,‹_›,
      All B,which id,generate split (full_boxes split)⟩

end Graviterra.History

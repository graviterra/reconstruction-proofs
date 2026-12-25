module
public import Mathlib.Data.Set.Lattice.Bounded

@[expose] public section

/-!
# Graviterra · Exchange witnesses and maximal anti-exchange subclosures

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

All statements concern ordinary set closures on the same ground set. The ambient
closure need not satisfy anti-exchange. The order on closures is pointwise inclusion.
-/

namespace Graviterra.Saturation

variable {V : Type*}

structure IsClosure (C : Set V → Set V) : Prop where
  ext : ∀ A, A ⊆ C A
  mono : ∀ {A B}, A ⊆ B → C A ⊆ C B
  idem : ∀ A, C (C A) ⊆ C A

def Anti (C : Set V → Set V) : Prop :=
  ∀ (A : Set V) (x y : V), x ∉ C A → y ∉ C A →
    x ∈ C (insert y A) → y ∈ C (insert x A) → x = y

def Below (D C : Set V → Set V) : Prop := ∀ A, D A ⊆ C A

structure Piece (C D : Set V → Set V) : Prop where
  closed : IsClosure D
  anti : Anti D
  below : Below D C

/-- Elements which can be added when they were initially absent. -/
def roots (C : Set V → Set V) : Set V := {x | x ∈ C {z | z ≠ x}}

/-- Retain every conclusion in B and no other nontrivial conclusion. -/
def trim (C : Set V → Set V) (B A : Set V) : Set V := A ∪ (B ∩ C A)

def cut (x y : V) : Set V := {z | z ≠ x ∧ z ≠ y}

/-- Two redundant elements which cannot be added if both are omitted. -/
def K (C : Set V → Set V) (x y : V) : Prop :=
  x ≠ y ∧ x ∈ roots C ∧ y ∈ roots C ∧ x ∉ C (cut x y) ∧ y ∉ C (cut x y)

/-- Exchange witnessed at any context. -/
def H (C : Set V → Set V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ A, x ∉ C A ∧ y ∉ C A ∧ x ∈ C (insert y A) ∧ y ∈ C (insert x A)

def Independent (E : V → V → Prop) (B : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ B → y ∈ B → ¬ E x y

variable {C D E : Set V → Set V} {A B F : Set V} {x y : V}

theorem root_of_added (h : IsClosure C) (out : x ∉ A) (inside : x ∈ C A) :
    x ∈ roots C :=
  h.mono (B := {z | z ≠ x}) (fun _ hz eq => out (eq ▸ hz)) inside

theorem trim_below (h : IsClosure C) (B : Set V) : Below (trim C B) C :=
  fun A _ hz => Or.elim hz (fun ha => h.ext A ha) (fun hb => hb.2)

theorem trim_closed (h : IsClosure C) (B : Set V) : IsClosure (trim C B) where
  ext _ _ ha := Or.inl ha
  mono sub _ hz := Or.elim hz (fun ha => Or.inl (sub ha))
    (fun hb => Or.inr ⟨hb.1, h.mono sub hb.2⟩)
  idem A _ hz := Or.elim hz id (fun hb =>
    Or.inr ⟨hb.1, h.idem A (h.mono (trim_below h B A) hb.2)⟩)

theorem trim_mono (sub : B ⊆ F) : Below (trim C B) (trim C F) :=
  fun _ _ hz => Or.elim hz Or.inl (fun hb => Or.inr ⟨sub hb.1, hb.2⟩)

theorem roots_mono (h : Below D C) : roots D ⊆ roots C :=
  fun x hx => h {z | z ≠ x} hx

theorem roots_trim (sub : B ⊆ roots C) : roots (trim C B) = B := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    exact Or.elim hx (fun hi => False.elim (hi rfl)) (fun hb => hb.1)
  · intro hx
    exact Or.inr ⟨hx, sub hx⟩

theorem below_saturation (d : IsClosure D) (le : Below D C) : Below D (trim C (roots D)) := by
  intro A x hx
  by_cases ha : x ∈ A
  · exact Or.inl ha
  exact Or.inr ⟨root_of_added d ha hx, le A hx⟩

theorem trim_anti_iff (h : IsClosure C) : Anti (trim C B) ↔ Independent (H C) B := by
  constructor
  · intro a x y bx by'
    rintro ⟨ne, A, ax, ay, ix, iy⟩
    exact ne (a A x y (fun hx => ax (trim_below h B A hx))
      (fun hy => ay (trim_below h B A hy)) (Or.inr ⟨bx, ix⟩) (Or.inr ⟨by', iy⟩))
  · intro ind A x y ax ay ix iy
    by_contra ne
    have dx : x ∈ B ∩ C (insert y A) :=
      Or.resolve_left ix (fun hx => Or.elim hx ne (fun ha => ax (Or.inl ha)))
    have dy : y ∈ B ∩ C (insert x A) :=
      Or.resolve_left iy (fun hy => Or.elim hy (Ne.symm ne) (fun ha => ay (Or.inl ha)))
    exact ind dx.1 dy.1 ⟨ne, A, (fun h₁ => ax (Or.inr ⟨dx.1,h₁⟩)),
      (fun h₂ => ay (Or.inr ⟨dy.1,h₂⟩)), dx.2, dy.2⟩

theorem trim_piece (h : IsClosure C) (ind : Independent (H C) B) : Piece C (trim C B) :=
  ⟨trim_closed h B, (trim_anti_iff h).mpr ind, trim_below h B⟩

theorem cut_left (x y : V) : {z | z ≠ x} ⊆ insert y (cut x y) := by
  intro z hx
  by_cases hy : z = y
  · exact Or.inl hy
  exact Or.inr ⟨hx, hy⟩

theorem cut_right (x y : V) : {z | z ≠ y} ⊆ insert x (cut x y) := by
  intro z hy
  by_cases hx : z = x
  · exact Or.inl hx
  exact Or.inr ⟨hx, hy⟩

theorem K_imp_H (h : IsClosure C) (e : K C x y) : H C x y := by
  obtain ⟨ne, rx, ry, ax, ay⟩ := e
  exact ⟨ne, cut x y, ax, ay, h.mono (cut_left x y) rx, h.mono (cut_right x y) ry⟩

theorem roots_independent (d : Piece C D) : Independent (K C) (roots D) := by
  intro x y rx ry
  rintro ⟨ne, _, _, ax, ay⟩
  exact ne (d.anti (cut x y) x y (fun hx => ax (d.below _ hx))
    (fun hy => ay (d.below _ hy)) (d.closed.mono (cut_left x y) rx)
    (d.closed.mono (cut_right x y) ry))

/-- The single premise V minus the two endpoints adds both at once. -/
def trigger (x y : V) (A : Set V) : Set V := {z | z ∈ A ∨ cut x y ⊆ A}

theorem trigger_closed (x y : V) : IsClosure (trigger x y) where
  ext _ _ h := Or.inl h
  mono sub _ hz := Or.elim hz (fun ha => Or.inl (sub ha))
    (fun hcut => Or.inr (Set.Subset.trans hcut sub))
  idem A _ hz := by
    rcases hz with ha | ht
    · exact ha
    right
    intro z hz
    exact Or.elim (ht hz) id (fun full => full hz)

theorem trigger_anti (x y : V) : Anti (trigger x y) := by
  intro A i j ai aj ij ji
  by_contra ne
  have tj : cut x y ⊆ insert j A :=
    Or.resolve_left ij (fun h => Or.elim h ne (fun hi => ai (Or.inl hi)))
  have ti : cut x y ⊆ insert i A :=
    Or.resolve_left ji (fun h => Or.elim h (Ne.symm ne) (fun hj => aj (Or.inl hj)))
  apply ai
  right
  intro z hz
  rcases ti hz with rfl | h
  · exact Or.resolve_left (tj hz) ne
  exact h

theorem trigger_below (h : IsClosure C) (e : H C x y) (miss : ¬ K C x y) :
    Below (trigger x y) C := by
  obtain ⟨ne, A, ax, ay, ix, iy⟩ := e
  have sub : A ⊆ cut x y := fun z hz =>
    ⟨fun eq => ax (h.ext A (eq ▸ hz)), fun eq => ay (h.ext A (eq ▸ hz))⟩
  have rx := root_of_added h (A := insert y A)
    (fun hx => Or.elim hx ne (fun ha => ax (h.ext A ha))) ix
  have ry := root_of_added h (A := insert x A)
    (fun hy => Or.elim hy (Ne.symm ne) (fun ha => ay (h.ext A ha))) iy
  have coverX : y ∈ C (cut x y) → x ∈ C (cut x y) := fun hy =>
    h.idem _ (h.mono (Set.insert_subset hy (Set.Subset.trans sub (h.ext _))) ix)
  have coverY : x ∈ C (cut x y) → y ∈ C (cut x y) := fun hx =>
    h.idem _ (h.mono (Set.insert_subset hx (Set.Subset.trans sub (h.ext _))) iy)
  have hx : x ∈ C (cut x y) := by
    by_contra nx
    exact miss ⟨ne, rx, ry, nx, fun hy => nx (coverX hy)⟩
  intro S z hz
  rcases hz with hs | full
  · exact h.ext _ hs
  apply h.mono full
  by_cases zx : z = x
  · exact zx.symm ▸ hx
  by_cases zy : z = y
  · exact zy.symm ▸ coverY hx
  exact h.ext _ ⟨zx,zy⟩

/-- All exchange witnesses can be moved to the complement of their two labels
exactly when each anti-exchange subclosure can be enlarged to the full truncation
on its own set of possible new conclusions. -/
theorem saturation_iff (h : IsClosure C) :
    (K C = H C) ↔ ∀ D, Piece C D → Piece C (trim C (roots D)) := by
  constructor
  · intro eq D d
    apply trim_piece h
    rw [← eq]
    exact roots_independent d
  · intro sat
    funext x y
    apply propext
    refine ⟨K_imp_H h, fun e => ?_⟩
    by_contra miss
    have d : Piece C (trigger x y) :=
      ⟨trigger_closed x y, trigger_anti x y, trigger_below h e miss⟩
    have rx : x ∈ roots (trigger x y) := Or.inr (fun _ hz => hz.1)
    have ry : y ∈ roots (trigger x y) := Or.inr (fun _ hz => hz.2)
    exact (trim_anti_iff h).mp (sat _ d).anti rx ry e

/-- Inclusion-maximal independent subset of the possible new conclusions. -/
structure MaxIndependent (C : Set V → Set V) (B : Set V) : Prop where
  active : B ⊆ roots C
  free : Independent (K C) B
  maximal : ∀ F, F ⊆ roots C → Independent (K C) F → B ⊆ F → F ⊆ B

/-- Maximal in the order of anti-exchange subclosures of C. -/
structure MaxPiece (C D : Set V → Set V) : Prop where
  piece : Piece C D
  maximal : ∀ E, Piece C E → Below D E → Below E D

theorem maximal_roots (h : IsClosure C) (eq : K C = H C) (m : MaxPiece C D) :
    MaxIndependent C (roots D) ∧ D = trim C (roots D) := by
  have d := m.piece
  have le := below_saturation d.closed d.below
  have ge := m.maximal _ ((saturation_iff h).mp eq _ d) le
  refine ⟨⟨roots_mono d.below, roots_independent d, ?_⟩, ?_⟩
  · intro F sub free inc
    rw [eq] at free
    have cmp : Below D (trim C F) :=
      fun A => Set.Subset.trans (le A) (trim_mono inc A)
    have rev := roots_mono (m.maximal _ (trim_piece h free) cmp)
    rw [roots_trim sub] at rev
    exact rev
  · funext A
    exact Set.Subset.antisymm (le A) (ge A)

theorem maximal_trim (h : IsClosure C) (eq : K C = H C) (m : MaxIndependent C B) :
    MaxPiece C (trim C B) := by
  have free := m.free
  rw [eq] at free
  refine ⟨trim_piece h free, ?_⟩
  intro E d le A
  have inc := roots_mono le
  rw [roots_trim m.active] at inc
  have sub := m.maximal _ (roots_mono d.below) (roots_independent d) inc
  exact Set.Subset.trans (below_saturation d.closed d.below A) (trim_mono sub A)

/-- Under the saturation criterion, the inverse maps between maximal pieces and
maximal independent sets are taking the possible conclusions and truncating. -/
theorem maximal_classification (h : IsClosure C) (eq : K C = H C) :
    MaxPiece C D ↔ ∃! B, MaxIndependent C B ∧ D = trim C B := by
  constructor
  · intro m
    refine ⟨roots D, maximal_roots h eq m, ?_⟩
    rintro F ⟨f, hd⟩
    rw [hd, roots_trim f.active]
  · rintro ⟨B, ⟨m, rfl⟩, _⟩
    exact maximal_trim h eq m

variable {ι : Type*}

/-- Union is evaluated separately on every premise, without closing the union. -/
def Represents (C : Set V → Set V) (family : ι → Set V → Set V) : Prop :=
  (∀ i, Piece C (family i)) ∧ (∀ A x, x ∈ C A ↔ ∃ i, x ∈ family i A)

def Proper (G : V → V → Prop) (f : V → ι) : Prop :=
  ∀ ⦃x y⦄, G x y → f x ≠ f y

/-- Lower bound using only the complements of pairs. -/
theorem cover_to_coloring [Nonempty ι] {family : ι → Set V → Set V}
    (rep : Represents C family) : ∃ f : V → ι, Proper (K C) f := by
  have find : ∀ x : V, ∃ i, x ∈ roots C → x ∈ roots (family i) := by
    intro x
    by_cases rx : x ∈ roots C
    · obtain ⟨i, hi⟩ := (rep.2 {z | z ≠ x} x).mp rx
      exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.arbitrary ι, fun hx => False.elim (rx hx)⟩
  choose f hf using find
  refine ⟨f, ?_⟩
  intro x y e same
  have ry := hf y e.2.2.1
  rw [← same] at ry
  exact roots_independent (rep.1 _) (hf x e.2.1) ry e

/-- Upper bound using exchanges in arbitrary contexts. -/
theorem coloring_to_cover (h : IsClosure C) {f : V → ι} (proper : Proper (H C) f) :
    Represents C (fun i => trim C {x | f x = i}) := by
  constructor
  · intro i
    apply trim_piece h
    intro x y hx hy e
    exact proper e (Eq.trans hx (Eq.symm hy))
  · intro A x
    constructor
    · intro hx
      exact ⟨f x, Or.inr ⟨rfl,hx⟩⟩
    · rintro ⟨i, hi⟩
      exact trim_below h {z | f z = i} A hi

/-- This holds for every nonempty color type, even on infinite ground sets. -/
theorem cover_iff_coloring [Nonempty ι] (h : IsClosure C) (eq : K C = H C) :
    (∃ family : ι → Set V → Set V, Represents C family) ↔
    ∃ f : V → ι, Proper (K C) f := by
  constructor
  · rintro ⟨_, rep⟩
    exact cover_to_coloring rep
  · rintro ⟨f, proper⟩
    rw [eq] at proper
    exact ⟨_, coloring_to_cover h proper⟩

/-- The one-step neighborhood rule. On a symmetric graph this is already a
closure. See M. Gadouleau, *Closure solvability for network coding and secret
sharing*, Definition 2, where general directed graphs require iteration. -/
def neighborhood (G : V → V → Prop) (A : Set V) : Set V :=
  {x | x ∈ A ∨ ∀ y, G x y → y ∈ A}

variable {G : V → V → Prop}

theorem neighborhood_closed (sym : ∀ ⦃x y⦄, G x y → G y x) :
    IsClosure (neighborhood G) where
  ext _ _ hx := Or.inl hx
  mono sub _ hx := Or.elim hx (fun h => Or.inl (sub h))
    (fun h => Or.inr (fun y e => sub (h y e)))
  idem A x hx := by
    rcases hx with ha | all
    · exact ha
    by_cases ax : x ∈ A
    · exact Or.inl ax
    right
    intro y e
    exact Or.resolve_right (all y e) (fun back => ax (back x (sym e)))

theorem neighborhood_K (sym : ∀ ⦃x y⦄, G x y → G y x) (irr : ∀ x, ¬ G x x) :
    K (neighborhood G) = G := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_, _, _, ax, _⟩
    by_contra ne
    apply ax
    right
    intro z e
    exact ⟨fun eq => irr x (eq ▸ e), fun eq => ne (eq ▸ e)⟩
  · intro e
    have root : ∀ z, z ∈ roots (neighborhood G) :=
      fun z => Or.inr (fun _ edge eq => irr z (eq ▸ edge))
    refine ⟨fun eq => irr y (eq ▸ e), root x, root y, ?_, ?_⟩
    · rintro (hx | hx)
      · exact hx.1 rfl
      exact (hx y e).2 rfl
    · rintro (hy | hy)
      · exact hy.2 rfl
      exact (hy x (sym e)).1 rfl

theorem neighborhood_H (sym : ∀ ⦃x y⦄, G x y → G y x) (irr : ∀ x, ¬ G x x) :
    H (neighborhood G) = G := by
  funext x y
  apply propext
  constructor
  · rintro ⟨ne, A, ax, _, ix, _⟩
    by_contra miss
    apply ax
    rcases ix with hi | all
    · exact Or.inl (Or.resolve_left hi ne)
    exact Or.inr (fun z edge => Or.resolve_left (all z edge) (fun eq => miss (eq ▸ edge)))
  · intro e
    apply K_imp_H (neighborhood_closed sym)
    rw [neighborhood_K sym irr]
    exact e

/-- For a simple graph, the minimum number of anti-exchange pieces equals its
chromatic number, expressed without taking an infimum over color types. -/
theorem neighborhood_cover_iff [Nonempty ι] (sym : ∀ ⦃x y⦄, G x y → G y x)
    (irr : ∀ x, ¬ G x x) :
    (∃ family : ι → Set V → Set V, Represents (neighborhood G) family) ↔
    ∃ f : V → ι, Proper G f := by
  have eq := (neighborhood_K sym irr).trans (neighborhood_H sym irr).symm
  rw [cover_iff_coloring (neighborhood_closed sym) eq, neighborhood_K sym irr]

end Graviterra.Saturation

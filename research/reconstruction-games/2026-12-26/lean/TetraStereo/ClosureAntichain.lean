module
public import TetraStereo.ClosureMixed

@[expose] public section
/-!
# Graviterra • A fixed context can program every mixed antichain

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

We give each closure value one certificate. Matching the target cost
exhausts every slot. A separate private marker on each letter, including
two blanks, suffices for simultaneous primitive coatomisticity.
-/

noncomputable section
namespace Graviterra.History.MixedProgram
open Graviterra.Capped Finset
open scoped Classical

variable {V J Q : Type}
abbrev Job (J V : Type) := J × Set V
abbrev Slot (b : J → Q → ℕ) (j : J) := Σ q, Fin (b j q)
abbrev Letter (b : J → Q → ℕ) (V : Type) :=
  (Σ p : Job J V, Slot b p.1) ⊕ Bool
abbrev Guards (b : J → Q → ℕ) (V : Type) := ∀ p : Job J V, Slot b p.1
abbrev Space (b : J → Q → ℕ) (V : Type) :=
  V ⊕ Guards b V ⊕ (Q × Letter b V)

variable (b : J → Q → ℕ) (C : J → Set V → Set V)

def point (a : V) : Space b V := Sum.inl a
def guard (g : Guards b V) : Space b V := Sum.inr (Sum.inl g)
def mark (q : Q) (e : Letter b V) : Space b V := Sum.inr (Sum.inr (q,e))

def pin (p : Job J V) (q : Q) (i : Fin (b p.1 q)) : Letter b V :=
  .inl ⟨p,q,i⟩

def cut (q : Q) (e : Letter b V) : Set (Space b V) :=
  {x | match x with
    | .inl a => ∃ (p : Job J V) (i : Fin (b p.1 q)), e = pin b p q i ∧ a ∈ C p.1 p.2
    | .inr (.inl g) => ∃ (p : Job J V) (i : Fin (b p.1 q)), e = pin b p q i ∧ g p = ⟨q,i⟩
    | .inr (.inr z) => z = (q,e)}

def primitive (q : Q) := hull (Set.range (cut b C q))

theorem primitive_coat (q : Q) : Coatomistic (primitive b C q) := by
  have closed : Closed (primitive b C q) := by
    refine ⟨?_,hull_ext _,?_,?_⟩
    · refine Set.Subset.antisymm ?_ (Set.empty_subset _)
      intro a ha
      have h (z : Bool) : a ∈ cut b C q (.inr z) := ha _ ⟨.inr z,rfl⟩ (Set.empty_subset _)
      have yes := h true
      have no := h false
      rcases a with a|g|⟨u,e⟩ <;> simp [cut,pin] at yes no
      exact Bool.false_ne_true (Sum.inr.inj (no.2.symm.trans yes.2))
    · exact fun sub _ hx _ hy su => hx _ hy (sub.trans su)
    · exact fun _ => Set.Subset.antisymm
        (fun _ hx Y hy sub => hx _ hy fun _ hz => hz Y hy sub) (hull_ext _ _)
  apply coatom closed (generated (cut b C q))
  intro e f sub
  have own : mark b q e ∈ cut b C q f := sub (show mark b q e ∈ cut b C q e from rfl)
  have eq : (q,e) = (q,f) := own
  rw [Prod.mk.inj eq |>.2]

def row (p : Job J V) (q : Q) : Finset (Letter b V) := univ.image (pin b p q)

theorem mem_row (p : Job J V) (q : Q) (i : Fin (b p.1 q)) :
    pin b p q i ∈ row b p q := mem_image_of_mem _ (mem_univ _)

theorem row_size (p : Job J V) (q : Q) : (row b p q).card = b p.1 q := by
  have inj : Function.Injective (pin b p q) := by
    intro i j h
    simpa [pin] using h
  simp [row,card_image_of_injective _ inj]

theorem trace (pos : ∀ j, ∃ q, 0 < b j q) (p : Job J V) (a : V) :
    point b a ∈ Total (cut b C) (row b p) ↔ a ∈ C p.1 p.2 := by
  constructor
  · rintro ⟨q,e,he,u,i,rfl,mem⟩
    obtain ⟨j,_,eq⟩ := mem_image.mp he
    have same : p = u := congrArg Sigma.fst (Sum.inl.inj eq)
    rwa [same]
  · intro mem
    obtain ⟨q,hq⟩ := pos p.1
    exact ⟨q,_,mem_row _ p q ⟨0,hq⟩,p,_,rfl,mem⟩

theorem guard_covered (p : Job J V) (g : Guards b V) :
    guard b g ∈ Total (cut b C) (row b p) :=
  ⟨(g p).1,_,mem_row _ p _ (g p).2,p,_,rfl,rfl⟩

theorem certificate_forced {t : Q → Finset (Letter b V)}
    (cover : ∀ g, guard b g ∈ Total (cut b C) t) :
    ∃ p, ∀ q, row b p q ⊆ t q := by
  by_contra! none
  have omission (p : Job J V) :
      ∃ x : Slot b p.1, pin b p x.1 x.2 ∉ t x.1 := by
    obtain ⟨q,miss⟩ := none p
    obtain ⟨e,mem,absent⟩ := not_subset.mp miss
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact ⟨⟨q,i⟩,absent⟩
  choose g missed using omission
  obtain ⟨q,e,he,p,i,rfl,chosen⟩ := cover g
  have h := missed p
  rw [chosen] at h
  exact h he

theorem decode (pos : ∀ j, ∃ q, 0 < b j q)
    (anti : ∀ j k, b j ≤ b k → j = k) (cl : ∀ j, Closed (C j))
    (j : J) (A : Set V) (a : V) :
    point b a ∉ Mixed (primitive b C) (b j) (Labels (point b) (guard b) A) ↔ a ∉ C j A := by
  rw [mixed_iff (fun q => (primitive_coat b C q).1) (fun q => generated (cut b C q))]
  constructor
  · rintro ⟨t,cost,sub,out⟩
    obtain ⟨⟨k,F⟩,inc⟩ := certificate_forced b C (t := t) (fun g => sub (Or.inr ⟨g,rfl⟩))
    have eq : k = j := anti k j fun q => by
      simpa [row_size] using (card_le_card (inc q)).trans (cost q)
    subst k
    have same : row b (j,F) = t := by
      funext q
      exact eq_of_subset_of_card_le (inc q) (by simpa [row_size] using cost q)
    subst t
    have inside : A ⊆ C j F := fun x h =>
      (trace b C pos (j,F) x).mp (sub (Or.inl ⟨x,h,rfl⟩))
    intro mem
    have big := (cl j).mono inside mem
    rw [(cl j).idem] at big
    exact out ((trace b C pos (j,F) a).mpr big)
  · intro miss
    refine ⟨row b (j,A),fun q => (row_size _ _ q).le,?_,fun h => miss ((trace b C pos _ _).mp h)⟩
    rintro _ (⟨x,mem,rfl⟩|⟨g,rfl⟩)
    · exact (trace b C pos _ _).mpr ((cl j).ext _ mem)
    · exact guard_covered _ _ _ _

/-- CONTRACTIONS §3. Coatomistic primitives, one finite ambient space
and one guard set. The output closures are arbitrary. -/
theorem universal [Fintype V] [Fintype J] [Fintype Q]
    (pos : ∀ j, ∃ q, 0 < b j q)
    (anti : ∀ j k, b j ≤ b k → j = k) (cl : ∀ j, Closed (C j)) :
    ∃ (W G : Type) (_ : Finite W) (_ : Finite G) (v : V → W) (g : G → W)
      (P : Q → Set W → Set W), Function.Injective (Sum.elim v g) ∧
      (∀ q, Coatomistic (P q)) ∧
      ∀ j A, v ⁻¹' Mixed P (b j) (Labels v g A) = C j A := by
  refine ⟨Space b V,Guards b V,inferInstance,inferInstance,point b,guard b,primitive b C,?_,
    primitive_coat b C,?_⟩
  · rintro (a|x) (u|y) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · exact False.elim (Sum.inl_ne_inr h)
    · exact False.elim (Sum.inr_ne_inl h)
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))
  · intro j A
    ext a
    exact not_iff_not.mp (decode b C pos anti cl j A a)

end Graviterra.History.MixedProgram

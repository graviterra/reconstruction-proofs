module
public import TetraStereo.ClosureFinite
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section
/-!
# Graviterra • Countable sampling of a mixed experiment

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The construction closes a countable sample of labels and probes under
finitely supported requests for witnesses. It avoids selecting a countable
subproduct by an explicit ordering of coordinates.
-/

noncomputable section
namespace Graviterra.History.Sample
open Graviterra.Capped Finset
open scoped Classical
variable {W Q Z L : Type} {C : Q → Set W → Set W}

theorem close (need give : L → Set Z) (finite : ∀ l, (need l).Finite)
    (small : ∀ l, (give l).Countable)
    (loc : ∀ A : Set Z, A.Countable → {l | need l ⊆ A}.Countable)
    {seed : Set Z} (h : seed.Countable) :
    ∃ A : Set Z, A.Countable ∧ seed ⊆ A ∧ ∀ l, need l ⊆ A → give l ⊆ A := by
  let stage : ℕ → Set Z := Nat.rec seed (fun _ A => A ∪ ⋃ l ∈ {l | need l ⊆ A}, give l)
  have mono : Monotone stage := monotone_nat_of_le_succ (fun n => Set.subset_union_left)
  have ct (n) : (stage n).Countable := by
    induction n with
    | zero => exact h
    | succ n ih => exact ih.union ((loc _ ih).biUnion fun l _ => small l)
  refine ⟨⋃ n, stage n,Set.countable_iUnion ct,Set.subset_iUnion stage 0,?_⟩
  intro l sub
  have bound (X : Set Z) (fin : X.Finite) (inc : X ⊆ ⋃ n, stage n) :
      ∃ n, X ⊆ stage n := by
    induction X,fin using Set.Finite.induction_on with
    | empty => exact ⟨0,Set.empty_subset _⟩
    | @insert a X _ _ ih =>
      obtain ⟨n,hn⟩ := ih ((Set.subset_insert _ _).trans inc)
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (inc (Set.mem_insert a X))
      exact ⟨max n m,Set.insert_subset (mono (le_max_right _ _) hm)
        (hn.trans (mono (le_max_left _ _)))⟩
  obtain ⟨n,hn⟩ := bound _ (finite l) sub
  exact fun z hz => Set.mem_iUnion.mpr ⟨n+1,Or.inr (Set.mem_biUnion hn hz)⟩

theorem fs_count {Y : Set Z} (small : Y.Countable) :
    {s : Finset Z | ↑s ⊆ Y}.Countable := by
  have ct := (Set.countable_ofPred_finite_subset small).preimage (f := fun s : Finset Z => (s : Set Z))
    Finset.coe_injective
  apply ct.mono; intro s h; exact ⟨s.finite_toSet,h⟩

abbrev Tok (C : Q → Set W → Set W) := W ⊕ (Σ q, Cut (C q))
abbrev Raw (C : Q → Set W → Set W) := ∀ q, Finset (Cut (C q))
abbrev Req (C : Q → Set W → Set W) := W × Finset W × Raw C × Raw C × (Q → ℕ)

def tag (q : Q) (d : Cut (C q)) : Tok C := .inr ⟨q,d⟩
def people (A : Set (Tok C)) : Set W := Sum.inl ⁻¹' A
def deck (A : Set (Tok C)) (q : Q) := tag q ⁻¹' A
def uses (t : Raw C) : Set (Tok C) := ⋃ q, tag q '' (t q : Set (Cut (C q)))
def need (l : Req C) : Set (Tok C) :=
  insert (.inl l.1) ((Sum.inl '' (l.2.1 : Set W)) ∪ uses l.2.2.1 ∪ uses l.2.2.2.1)

variable [Fintype Q]

theorem uses_finite (t : Raw C) : (uses t).Finite :=
  Set.finite_iUnion fun _ => (Finset.finite_toSet _).image _

theorem need_finite (l : Req C) : (need l).Finite :=
  (((Finset.finite_toSet _).image _ |>.union (uses_finite _)).union (uses_finite _)).insert _

omit [Fintype Q] in
theorem used {A : Set (Tok C)} {t : Raw C} :
    uses t ⊆ A ↔ ∀ q, (t q : Set (Cut (C q))) ⊆ deck A q := by
  exact ⟨fun h q d hd => h (Set.mem_iUnion.mpr ⟨q,d,hd,rfl⟩), by
    intro h a ha
    obtain ⟨q,d,hd,rfl⟩ := Set.mem_iUnion.mp ha
    exact h q hd⟩

omit [Fintype Q] in
theorem small_deck {A : Set (Tok C)} (ct : A.Countable) (q : Q) :
    (deck A q).Countable := ct.preimage (by intro a b h;simpa [tag] using h)

theorem local_count (A : Set (Tok C)) (ct : A.Countable) :
    {l : Req C | need l ⊆ A}.Countable := by
  have hw : (people A).Countable := ct.preimage Sum.inl_injective
  have ht : {t : Raw C | ∀ q, (t q : Set (Cut (C q))) ⊆ deck A q}.Countable :=
    Set.countable_pi fun q => fs_count (small_deck ct q)
  have all := hw.prod ((fs_count hw).prod (ht.prod (ht.prod
    (Set.countable_univ (α := Q → ℕ)))))
  apply all.mono
  rintro ⟨x,B,t,u,b⟩ h
  simp only [Set.mem_ofPred,need,Set.insert_subset_iff,Set.union_subset_iff] at h
  exact ⟨h.1,fun a ha => h.2.1.1 ⟨a,ha,rfl⟩,used.mp h.2.1.2,used.mp h.2.2,Set.mem_univ _⟩

def union (t : Raw C) := Total (fun _ => Subtype.val) t

def MaximalAt (C : Q → Set W → Set W) (b : Q → ℕ) (u : Raw C) :=
  Coatomistic (Mixed C b) → ∀ v : Raw C, Cost b v → union u ⊆ union v →
    union v ≠ Set.univ → union v ⊆ union u

structure Complete (A : Set (Tok C)) : Prop where
  sense : ∀ t u : Raw C, uses t ⊆ A → uses u ⊆ A →
    (∀ a ∈ people A, a ∈ union t → a ∈ union u) → union t ⊆ union u
  lift : ∀ x ∈ people A, ∀ B : Finset W, ↑B ⊆ people A → ∀ t : Raw C, uses t ⊆ A →
    ∀ b, x ∉ Mixed C b (↑B ∪ union t) →
      ∃ u : Raw C, uses u ⊆ A ∧ Cost b u ∧ (↑B ∪ union t) ⊆ union u ∧
        x ∉ union u ∧ MaximalAt C b u

omit [Fintype Q] in
theorem fixes {b : Q → ℕ} {u : Raw C} (cost : Cost b u) :
    Mixed C b (union u) = union u :=
  Set.Subset.antisymm (fun _ hx => by_contra fun out => hx ⟨u,cost,Set.Subset.rfl,out⟩)
    ((mixed_closed _ _).ext _)

omit [Fintype Q] in
theorem select {b : Q → ℕ} {x : W} {A : Set W} (out : x ∉ Mixed C b A) :
    ∃ u : Raw C, Cost b u ∧ A ⊆ union u ∧ x ∉ union u ∧ MaximalAt C b u := by
  by_cases coat : Coatomistic (Mixed C b)
  · obtain ⟨Y,sub,no,fix,maxi⟩ := coat.2 A x out
    obtain ⟨u,cost,inc,miss⟩ := not_not.mp (show ¬¬ ∃ u : Raw C, Cost b u ∧
      Y ⊆ union u ∧ x ∉ union u from (show x ∉ Mixed C b Y by rwa [fix]))
    have eq := maxi _ (fixes cost) inc (fun all => miss (all.symm ▸ Set.mem_univ x))
    refine ⟨u,cost,sub.trans inc,miss,fun _ v c s proper => ?_⟩
    exact (maxi _ (fixes c) (inc.trans s) proper).le.trans eq.ge
  · obtain ⟨u,cost,inc,miss⟩ := not_not.mp (show ¬¬ ∃ u : Raw C, Cost b u ∧
      A ⊆ union u ∧ x ∉ union u from out)
    exact ⟨u,cost,inc,miss,fun h => False.elim (coat h)⟩

theorem complete {seed : Set (Tok C)} (h : seed.Countable) (nonempty : (people seed).Nonempty) :
    ∃ A : Set (Tok C), A.Countable ∧ seed ⊆ A ∧ Complete A := by
  have response (l : Req C) :
      ∃ g : Set (Tok C), g.Countable ∧
        ((∀ a, Sum.inl a ∈ g → a ∈ union l.2.2.1 → a ∈ union l.2.2.2.1) →
          union l.2.2.1 ⊆ union l.2.2.2.1) ∧
        (l.1 ∉ Mixed C l.2.2.2.2 (↑l.2.1 ∪ union l.2.2.1) →
          ∃ u : Raw C, uses u ⊆ g ∧ Cost l.2.2.2.2 u ∧ (↑l.2.1 ∪ union l.2.2.1) ⊆ union u ∧
            l.1 ∉ union u ∧ MaximalAt C l.2.2.2.2 u) := by
    rcases l with ⟨x,B,t,v,b⟩
    have single : ∃ a, (a ∈ union t → a ∈ union v) → union t ⊆ union v := by
      by_cases sub : union t ⊆ union v
      · exact ⟨x,fun _ => sub⟩
      obtain ⟨a,ha,miss⟩ := Set.not_subset.mp sub
      exact ⟨a,fun h => False.elim (miss (h ha))⟩
    obtain ⟨a,ha⟩ := single
    by_cases out : x ∉ Mixed C b (↑B ∪ union t)
    · obtain ⟨u,cost,inc,miss,maxi⟩ := select out
      exact ⟨insert (.inl a) (uses u),(uses_finite u).countable.insert _,
        fun h => ha (h a (Set.mem_insert _ _)),fun _ =>
          ⟨u,Set.subset_insert _ _,cost,inc,miss,maxi⟩⟩
    · exact ⟨{.inl a},Set.countable_singleton _,fun h => ha (h a rfl),fun f => False.elim (out f)⟩
  choose g small sense lift using response
  obtain ⟨A,ct,sub,sat⟩ := close need g need_finite small local_count h
  refine ⟨A,ct,sub,?_,?_⟩
  · intro t u ht hu given x hx
    have ne : (people A).Nonempty := nonempty.mono (Set.preimage_mono sub)
    obtain ⟨y,hy⟩ := ne
    let l : Req C := (y,∅,t,u,fun _ => 0)
    have inc : need l ⊆ A := Set.insert_subset hy (Set.union_subset
      (Set.union_subset (by simp [l]) ht) hu)
    exact sense l (fun a ha => given a (sat l inc ha)) hx
  · intro x hx B hb t ht b out
    let l : Req C := (x,B,t,t,b)
    have inc : need l ⊆ A := Set.insert_subset hx (Set.union_subset
      (Set.union_subset (fun _ ⟨a,ha,e⟩ => e ▸ hb ha) ht) ht)
    obtain ⟨u,inside,h⟩ := lift l out
    exact ⟨u,inside.trans (sat l inc),h⟩

end Graviterra.History.Sample

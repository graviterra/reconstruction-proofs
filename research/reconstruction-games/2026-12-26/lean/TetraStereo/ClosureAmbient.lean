module
public import TetraStereo.ClosureHistory
public import Mathlib.Data.Fintype.Prod

@[expose] public section
/-!
# Graviterra • Fixed-context realization on actual normalized closures

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The canonical power is defined using all closed cuts. A generating family
is sufficient for all powers. Lifting cut families to larger label sets
makes every ambient power in an arbitrary finite window coatomistic.
-/

noncomputable section
namespace Graviterra.History
open Graviterra.Capped Finset
open scoped Classical

variable {V D E W G : Type} {C : Set W → Set W} {U : E → Set W} {n : ℕ}

def Generates (C : Set W → Set W) (U : E → Set W) :=
  ∀ A i, i ∉ C A ↔ ∃ e, A ⊆ U e ∧ i ∉ U e

def Power (C : Set W → Set W) (n : ℕ) :=
  hull {B | ∃ t : Finset (Cut C), t.card ≤ n ∧ B = join Subtype.val t}

def Coatomistic (C : Set W → Set W) :=
  Closed C ∧ ∀ A i, i ∉ C A → ∃ Y, A ⊆ Y ∧ i ∉ Y ∧ C Y = Y ∧
    ∀ T, C T = T → Y ⊆ T → T ≠ Set.univ → T = Y

theorem power_closed (C : Set W → Set W) (n : ℕ) : Closed (Power C n) := by
  apply hull_closed
  exact ⟨∅,by simp,by ext; simp [join]⟩

theorem generated (U : E → Set W) : Generates (hull (Set.range U)) U := by
  intro A i
  constructor
  · intro h
    unfold hull at h
    simp only [Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨Y,⟨⟨e,rfl⟩,sub,out⟩⟩ := h
    exact ⟨e,sub,out⟩
  · rintro ⟨e,sub,out⟩ h
    exact out (h (U e) ⟨e,rfl⟩ sub)

theorem generator_closed (cl : Closed C) (gen : Generates C U) (e : E) :
    C (U e) = U e := by
  refine Set.Subset.antisymm ?_ (cl.ext _)
  intro a ha
  by_contra out
  exact (gen _ a).mpr ⟨e,Set.Subset.rfl,out⟩ ha

theorem powered (cl : Closed C) (gen : Generates C U) (n : ℕ) (A : Set W) (a : W) :
    a ∉ Power C n A ↔ ∃ t : Finset E, t.card ≤ n ∧ A ⊆ join U t ∧ a ∉ join U t := by
  constructor
  · intro h
    unfold Power hull at h
    simp only [Set.mem_ofPred_eq,not_forall] at h
    obtain ⟨_,⟨s,size,rfl⟩,sub,out⟩ := h
    have pick (z : Cut C) (hz : z ∈ s) : ∃ e, z.val ⊆ U e ∧ a ∉ U e := by
      apply (gen _ _).mp
      rw [z.property]
      exact fun ha => out ⟨z,hz,ha⟩
    choose f hf using pick
    let t := s.attach.image fun z => f z.val z.property
    refine ⟨t,card_image_le.trans (by simpa using size),?_,?_⟩
    · intro b hb
      obtain ⟨z,hz,mem⟩ := sub hb
      exact ⟨f z hz,mem_image.mpr ⟨⟨z,hz⟩,mem_attach _ _,rfl⟩,(hf z hz).1 mem⟩
    · rintro ⟨e,he,ha⟩
      obtain ⟨z,_,rfl⟩ := mem_image.mp he
      exact (hf z.val z.property).2 ha
  · rintro ⟨t,size,sub,out⟩ h
    let f (e : E) : Cut C := ⟨U e,generator_closed cl gen e⟩
    apply out
    exact h _ ⟨t.image f,card_image_le.trans size, by ext; simp [join,f]⟩ sub

theorem cut_generates (cl : Closed C) : Generates C (fun z : Cut C => z.val) := by
  intro A a
  constructor
  · exact fun h => ⟨⟨C A,cl.idem A⟩,cl.ext _,h⟩
  · rintro ⟨z,sub,out⟩ ha
    have h := cl.mono sub ha
    rw [z.property] at h
    exact out h

theorem coatom (cl : Closed C) (gen : Generates C U)
    (anti : ∀ e d, U e ⊆ U d → U d ⊆ U e) : Coatomistic C := by
  refine ⟨cl,?_⟩
  intro A i h
  obtain ⟨e,sub,out⟩ := (gen _ _).mp h
  refine ⟨U e,sub,out,generator_closed cl gen e,?_⟩
  intro T fix inc proper
  have miss : ∃ a, a ∉ T := by
    by_contra! h
    exact proper (Set.eq_univ_of_forall h)
  obtain ⟨a,ha⟩ := miss
  obtain ⟨d,larger,_⟩ := (gen T a).mp (by rw [fix];exact ha)
  exact Set.Subset.antisymm (larger.trans (anti e d (inc.trans larger))) inc

def Labels (v : V → W) (g : G → W) (A : Set V) : Set W := v '' A ∪ Set.range g

def Readout (S : Series V) (C : Set W → Set W) (v : V → W) (g : G → W) : Prop :=
  Closed C ∧ Function.Injective (Sum.elim v g) ∧
    ∀ n, S.live n → ∀ A i, i ∉ S.C n A ↔ v i ∉ Power C n (Labels v g A)

theorem readout_iff (cl : Closed C) (gen : Generates C U)
    {v : V → W} {g : G → W} (inj : Function.Injective (Sum.elim v g)) (S : Series V) :
    Readout S C v g ↔ Realizes S (fun e => v ⁻¹' U e) (fun e => g ⁻¹' U e) := by
  have key (n : ℕ) (A : Set V) (i : V) :
      v i ∉ Power C n (Labels v g A) ↔
      ∃ s : Finset E, s.card ≤ n ∧ Legal (fun e => g ⁻¹' U e) s ∧
      A ⊆ join (fun e => v ⁻¹' U e) s ∧ i ∉ join (fun e => v ⁻¹' U e) s := by
    rw [powered cl gen]
    constructor
    · rintro ⟨s,size,sub,out⟩
      exact ⟨s,size,fun a => sub (Or.inr ⟨a,rfl⟩),
        fun a ha => sub (Or.inl ⟨a,ha,rfl⟩),out⟩
    · rintro ⟨s,size,h,sub,out⟩
      refine ⟨s,size,?_,out⟩
      rintro _ (⟨a,ha,rfl⟩|⟨a,rfl⟩)
      · exact sub ha
      · exact h a
  constructor
  · exact fun h n live A i => (h.2.2 n live A i).trans (key n A i)
  · exact fun h => ⟨cl,inj,fun n live A i => (h n live A i).trans (key n A i).symm⟩

/-- A coherent refinement of the generating system. Every support is at least
L, and every L-element support occurs on a filler. -/
structure Padded (U : E → Set W) (L : ℕ) : Prop where
  enough : ∀ a : W, ∃ t : Finset E, L ≤ t.card ∧ ∀ e ∈ t, a ∉ U e
  witness : ∀ t : Finset E, t.card ≤ L → ∀ e ∉ t,
    ∃ a, a ∉ join U t ∧ a ∈ U e

theorem padded_power [Fintype E] (cl : Closed C) (gen : Generates C U)
    {L : ℕ} (pad : Padded U L) (le : n ≤ L) : Coatomistic (Power C n) := by
  let B := {t : Finset E // t.card = n}
  let F (t : B) := join U t.val
  apply coatom (power_closed C n) (U := F)
  · intro A a
    rw [powered cl gen]
    constructor
    · rintro ⟨s,size,sub,out⟩
      obtain ⟨r,large,avoid⟩ := pad.enough a
      let supp := univ.filter (fun e => a ∉ U e)
      have sr : s ⊆ supp := fun e he =>
        mem_filter.mpr ⟨mem_univ _,fun h => out ⟨e,he,h⟩⟩
      have rr : r ⊆ supp := fun e he => mem_filter.mpr ⟨mem_univ _,avoid _ he⟩
      obtain ⟨t,st,tt,card⟩ := exists_subsuperset_card_eq sr size
        (le.trans (large.trans (card_le_card rr)))
      refine ⟨⟨t,card⟩,sub.trans (join_mono _ st),?_⟩
      rintro ⟨e,he,h⟩
      exact (mem_filter.mp (tt he)).2 h
    · rintro ⟨t,sub,out⟩
      exact ⟨t.val,t.property.le,sub,out⟩
  · intro t s sub
    have inc : t.val ⊆ s.val := by
      intro e he
      by_contra miss
      obtain ⟨a,out,mem⟩ := pad.witness _ (s.property.le.trans le) e miss
      exact out (sub ⟨e,he,mem⟩)
    have eq := eq_of_subset_of_card_le inc (by rw [s.property,t.property])
    exact join_mono U eq.ge

theorem duplicate_iff (S : Series V) (A : E → Set V) (B : E → Set G)
    {f : D → E} (sur : Function.Surjective f) :
    Realizes S (A ∘ f) (B ∘ f) ↔ Realizes S A B := by
  have transfer (n : ℕ) (X : Set V) (i : V) :
      (∃ t : Finset D, t.card ≤ n ∧ Legal (B ∘ f) t ∧ X ⊆ join (A ∘ f) t ∧
        i ∉ join (A ∘ f) t) ↔
      (∃ t : Finset E, t.card ≤ n ∧ Legal B t ∧ X ⊆ join A t ∧ i ∉ join A t) := by
    constructor
    · rintro ⟨t,size,h,inc,out⟩
      refine ⟨t.image f,card_image_le.trans size,?_⟩
      unfold Legal
      rw [join_image,join_image]
      exact ⟨h,inc,out⟩
    · rintro ⟨t,size,h,inc,out⟩
      choose g hg using sur
      refine ⟨t.image g,card_image_le.trans size,?_⟩
      unfold Legal
      rw [join_image,join_image]
      have eqA : (A ∘ f) ∘ g = A := by ext; simp [hg]
      have eqB : (B ∘ f) ∘ g = B := by ext; simp [hg]
      rw [eqA,eqB]
      exact ⟨h,inc,out⟩
  exact ⟨fun h n hn X i => (h n hn X i).trans (transfer n X i),
    fun h n hn X i => (h n hn X i).trans (transfer n X i).symm⟩

def Ambient (S : Series V) (G : Type) (L : ℕ) : Prop :=
  ∃ (W : Type) (_ : Finite W) (C : Set W → Set W) (v : V → W) (g : G → W),
    Readout S C v g ∧ Coatomistic C ∧ ∀ n ≤ L, Coatomistic (Power C n)

theorem realize_ambient [Finite V] [Finite G] [Fintype E] (S : Series V)
    (A : E → Set V) (B : E → Set G) (model : Realizes S A B)
    (d : E) (emptyA : A d = ∅) (emptyB : B d = ∅) (L : ℕ) :
    Ambient S G L := by
  let D := E × Fin (L+2)
  let Y := {t : Finset D // L+1 ≤ t.card}
  let W := (V ⊕ G) ⊕ Y
  let v : V → W := fun a => .inl (.inl a)
  let g : G → W := fun b => .inl (.inr b)
  let F (e : D) : Set W := {z | match z with
    | .inl (.inl a) => a ∈ A e.1
    | .inl (.inr b) => b ∈ B e.1
    | .inr t => e ∉ t.val}
  let C := hull (Set.range F)
  let blank := (univ : Finset (Fin (L+2))).image (fun k => (d,k))
  have count : blank.card = L+2 := by
    have inj : Function.Injective (fun k : Fin (L+2) => (d,k)) := by simp [Function.Injective]
    simp [blank,card_image_of_injective _ inj]
  have pad : Padded F (L+1) := by
    constructor
    · rintro ((a|b)|t)
      · refine ⟨blank,by omega,?_⟩
        intro e he
        obtain ⟨k,_,rfl⟩ := mem_image.mp he
        change a ∉ A d
        rw [emptyA]
        exact Set.notMem_empty _
      · refine ⟨blank,by omega,?_⟩
        intro e he
        obtain ⟨k,_,rfl⟩ := mem_image.mp he
        change b ∉ B d
        rw [emptyB]
        exact Set.notMem_empty _
      · exact ⟨t.val,t.property,fun _ he h => h he⟩
    · intro t _ e miss
      have card : L+1 ≤ ((univ : Finset D).erase e).card := by
        rw [card_erase_of_mem (mem_univ _)]
        have h := card_le_card (subset_univ blank)
        omega
      let y : Y := ⟨univ.erase e,card⟩
      refine ⟨.inr y,?_,?_⟩
      · rintro ⟨a,ha,h⟩
        have ne : a ≠ e := fun eq => miss (eq ▸ ha)
        exact h (mem_erase.mpr ⟨ne,mem_univ _⟩)
      · exact notMem_erase _ _
  have gen : Generates C F := generated F
  have cl : Closed C := by
    refine ⟨?_,hull_ext _,?_,?_⟩
    · refine Set.Subset.antisymm ?_ (Set.empty_subset _)
      intro a ha
      obtain ⟨t,sz,no⟩ := pad.enough a
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < t.card by omega)
      exact no e he (ha _ ⟨e,rfl⟩ (Set.empty_subset _))
    · exact fun sub _ hx _ hy su => hx _ hy (sub.trans su)
    · exact fun _ => Set.Subset.antisymm
        (fun _ hx Y hy sub => hx _ hy fun _ hz => hz Y hy sub) (hull_ext _ _)
  have inj : Function.Injective (Sum.elim v g) := by
    intro x y h
    have direct (x : V ⊕ G) : Sum.elim v g x = Sum.inl x := by cases x <;> rfl
    rw [direct,direct] at h
    exact Sum.inl.inj h
  have sur : Function.Surjective (Prod.fst : D → E) := fun e => ⟨(e,0),rfl⟩
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype G := Fintype.ofFinite _
  refine ⟨W,inferInstance,C,v,g,?_,?_,fun n le => padded_power cl gen pad (by omega)⟩
  · apply (readout_iff cl gen inj S).mpr
    exact (duplicate_iff S A B sur).mpr model
  · apply coatom cl gen
    intro e f sub
    by_cases eq : e = f
    · rw [eq]
    have miss : e ∉ ({f} : Finset D) := by simpa
    obtain ⟨a,out,inE⟩ := pad.witness {f} (by simp) e miss
    exact False.elim (out ⟨f,mem_singleton_self _,sub inE⟩)

theorem ambient_minimum [Finite V] [Finite G] [Nonempty G] (S : Series V) (L : ℕ) :
    Ambient S G L ↔
      ∃ B : Pos S → Set V, Split S B ∧ ∃ γ : G → Pick S, Boxes B γ := by
  constructor
  · rintro ⟨W,_,C,v,g,read,_,_⟩
    have gen := cut_generates read.1
    exact extract ((readout_iff read.1 gen read.2.1 S).mp read) (Or.inl ‹Nonempty G›)
  · rintro ⟨B,split,γ,boxes⟩
    let _ := finite_events S
    let _ : Fintype (Event S) := Fintype.ofFinite _
    let _ : Fintype V := Fintype.ofFinite _
    exact realize_ambient S (All B) (which γ) (generate split boxes)
      (.inr ⟨∅,empty_allowed S⟩) rfl rfl L

/-- CONTRACTIONS, §§1–2. The same characterization on any horizon, including
the infinite horizon. The construction above can always give coatomistic
ambient powers on an arbitrarily specified finite window. -/
theorem history_iff [Finite V] (S : Series V) (L : ℕ) :
    (∃ (G : Type) (_ : Finite G), Ambient S G L) ↔ ∃ B, Split S B := by
  constructor
  · rintro ⟨G,_,W,_,C,v,g,read,_,_⟩
    have gen := cut_generates read.1
    obtain ⟨B,split,_⟩ := extract ((readout_iff read.1 gen read.2.1 S).mp read)
      (Or.inr ⟨⟨∅,read.1.empty⟩,by simp⟩)
    exact ⟨B,split⟩
  · rintro ⟨B,split⟩
    let _ := finite_events S
    let _ : Fintype (Event S) := Fintype.ofFinite _
    let _ : Nonempty (Pick S) := ⟨fun p => ⟨0,S.pos p.property.1⟩⟩
    exact ⟨Pick S,inferInstance,
      (ambient_minimum S L).mpr ⟨B,split,id,full_boxes split⟩⟩

/-- The auxiliary coatomistic constraints do not change the guard count,
including zero. The original ambient space may be arbitrary finite. -/
theorem promote [Finite W] [Finite G] [Finite V] {S : Series V}
    {v : V → W} {g : G → W} (read : Readout S C v g) (L : ℕ) : Ambient S G L := by
  let _ : Fintype W := Fintype.ofFinite _
  exact realize_ambient S _ _ ((readout_iff read.1 (cut_generates read.1) read.2.1 S).mp read)
    ⟨∅,read.1.empty⟩ (by simp) (by simp) L

/-- Zero-guard case of the minimum theorem. -/
theorem unguarded [Finite V] (S : Series V) (one : S.live 1) (L : ℕ) :
    Ambient S Empty L ↔ ∀ n, S.live n → S.C n = Power (S.C 1) n := by
  constructor
  · rintro ⟨W,_,C,v,g,read,_,_⟩
    let A (e : Cut C) := v ⁻¹' e.val
    let B (e : Cut C) := g ⁻¹' e.val
    have model : Realizes S A B :=
      (readout_iff read.1 (cut_generates read.1) read.2.1 S).mp read
    have all (t : Finset (Cut C)) : Legal B t := fun a => a.elim
    have gen : Generates (S.C 1) A := by
      intro F i
      rw [model 1 one]
      constructor
      · rintro ⟨s,size,_,sub,out⟩
        by_cases h : s.Nonempty
        · obtain ⟨e,rfl⟩ := card_eq_one.mp (le_antisymm size (card_pos.mpr h))
          exact ⟨e,by simpa [join] using sub, by simpa [join] using out⟩
        · rw [not_nonempty_iff_eq_empty.mp h] at sub
          refine ⟨⟨∅,read.1.empty⟩,?_,?_⟩ <;> simp_all [A,join]
      · rintro ⟨e,sub,out⟩
        refine ⟨{e},by simp,all _,?_,?_⟩ <;> simpa [join]
    intro n hn
    ext F i
    apply not_iff_not.mp
    rw [model n hn,powered (S.closed one) gen]
    exact ⟨fun ⟨s,size,_,sub,out⟩ => ⟨s,size,sub,out⟩,
      fun ⟨s,size,sub,out⟩ => ⟨s,size,all _,sub,out⟩⟩
  · intro h
    have read : Readout S (S.C 1) id Empty.elim := by
      refine ⟨S.closed one,?_,?_⟩
      · rintro (x|x) (y|y) e
        · exact congrArg Sum.inl (show x = y from e)
        · exact y.elim
        · exact x.elim
        · exact x.elim
      · intro n hn F i
        have eq : Labels (id : V → V) (Empty.elim : Empty → V) F = F := by simp [Labels]; rintro _ ⟨x,_⟩; exact x.elim
        rw [eq,h n hn]
        rfl
    exact promote read L

/-- Copoints are exactly proper meet irreducibles in the arbitrary
intersection sense. The empty intersection excludes the top. -/
theorem irreducible {F : Set W} (fix : C F = F) :
    (∃ a, Pole C a F) ↔
      ∀ T : Set (Set W), (∀ X ∈ T, C X = X) → F = ⋂₀ T → F ∈ T := by
  constructor
  · rintro ⟨a,_,miss,maxi⟩ T closed eq
    have witness : ∃ X ∈ T, a ∉ X := by
      rw [eq,Set.mem_sInter] at miss
      push Not at miss
      exact miss
    obtain ⟨X,mem,ha⟩ := witness
    have sub : F ⊆ X := eq ▸ Set.sInter_subset_of_mem mem
    rw [Set.Subset.antisymm sub (maxi X sub (closed X mem) ha)]
    exact mem
  · intro h
    let T := {X | F ⊂ X ∧ C X = X}
    have sub : F ⊆ ⋂₀ T := fun _ ha => Set.mem_sInter.mpr fun _ hx => hx.1.1 ha
    have big : ¬ ⋂₀ T ⊆ F := fun back =>
      (h T (fun _ hx => hx.2) (Set.Subset.antisymm sub back)).1.2 Set.Subset.rfl
    obtain ⟨a,inside,out⟩ := Set.not_subset.mp big
    refine ⟨a,fix,out,?_⟩
    intro X inc closed miss
    by_contra larger
    exact miss (Set.mem_sInter.mp inside X ⟨⟨inc,larger⟩,closed⟩)

end Graviterra.History

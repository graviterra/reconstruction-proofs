module
public import TetraStereo.ClosureAmbient
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option

@[expose] public section
/-!
# Graviterra • An exact exponential guard cost

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The partitions are indexed by a type R. Each block is a copy of D.
A guard can serve at most one omission pattern R → D.
-/

noncomputable section
namespace Graviterra.History.Blocks
open Graviterra.Capped Finset
open scoped Classical

variable {R D E G : Type} [Fintype R] [Fintype D]

def block (r : R) : Set (R × D) := {x | x.1 = r}

omit [Fintype R] in
theorem block_size (r : R) : (block r : Set (R × D)).ncard = Fintype.card D := by
  have eq : (block r : Set (R × D)) = Set.range (Prod.mk r : D → R × D) := by
    ext ⟨s,d⟩
    simp [block,eq_comm]
  rw [eq,Set.ncard_range_of_injective (f := Prod.mk r) (by simp [Function.Injective])]
  simp

def Valid (n : ℕ) (F : Set (R × D)) : Prop :=
  F = Set.univ ∨ F.ncard < n ∨ F.ncard = n ∧ ∃ r, block r ⊆ F

def close (n : ℕ) (F : Set (R × D)) : Set (R × D) :=
  if Valid n F then F else Set.univ

omit [Fintype R] [Fintype D] in
theorem fixed {n : ℕ} {F : Set (R × D)} : close n F = F ↔ Valid n F := by
  unfold close
  split
  · simp_all
  · rename_i h
    exact ⟨fun eq => Or.inl eq.symm,fun z => False.elim (h z)⟩

def sample (R D : Type) [Fintype R] [Fintype D] : Series (R × D) where
  live n := 0 < n
  C := close
  pos h := h
  down _ h _ := h
  closed {n} hn := {
    empty := fixed.mpr (Or.inr (Or.inl (by simpa using hn)))
    ext X := by unfold close; split <;> simp
    mono := by
      intro X Y sub
      unfold close
      split
      · split <;> simp [sub]
      · rename_i bad
        split
        · rename_i hy
          rcases hy with rfl|lt|⟨eq,whole⟩
          · exact Set.Subset.rfl
          · exact False.elim (bad (Or.inr (Or.inl ((Set.ncard_le_ncard sub).trans_lt lt))))
          · by_cases h : X.ncard < n
            · exact False.elim (bad (Or.inr (Or.inl h)))
            · have same := Set.eq_of_subset_of_ncard_le sub (by omega)
              subst X
              exact False.elim (bad (Or.inr (Or.inr ⟨eq,whole⟩)))
        · exact Set.Subset.rfl
    idem := by
      intro X
      rw [fixed]
      unfold close
      split
      · assumption
      · exact Or.inl rfl }
  nested := by
    intro m n F _ _ le h
    rcases eq_or_lt_of_le le with rfl|lt
    · exact h
    rw [fixed] at h ⊢
    rcases h with h|h|⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))

def vis (e : Option (R × D)) : Set (R × D) := {x | some x = e}
def hit (e : Option (R × D)) : Set (R → D) := {p | ∀ x, e = some x → p x.1 = x.2}

omit [Fintype R] [Fintype D] in
theorem visible (s : Finset (Option (R × D))) (x : R × D) :
    x ∈ join vis s ↔ some x ∈ s := by simp [join,vis]

theorem spent (s : Finset (Option (R × D))) :
    (join vis s).ncard ≤ s.card ∧ (none ∈ s → (join vis s).ncard < s.card) := by
  let A := (join vis s).toFinset
  have sub : A.image some ⊆ s := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (visible s x).mp (by simpa [A] using hx)
  have cnt : (A.image some).card = (join vis s).ncard := by
    rw [card_image_of_injective _ (Option.some_injective _)]
    exact (Set.ncard_eq_toFinset_card' _).symm
  rw [← cnt]
  exact ⟨card_le_card sub,fun h => card_lt_card ⟨sub,fun inc =>
    (show none ∉ A.image some by simp) (inc h)⟩⟩

omit [Fintype R] [Fintype D] in 
theorem legal_whole (s : Finset (Option (R × D))) (h : Legal hit s)
    (absent : none ∉ s) : ∃ r, block r ⊆ join vis s := by
  by_contra! no
  have omitOne (r : R) : ∃ d, (r,d) ∉ join vis s := by
    obtain ⟨⟨a,d⟩,mem,miss⟩ := Set.not_subset.mp (no r)
    have eq : a = r := mem
    exact ⟨d,eq ▸ miss⟩
  choose p miss using omitOne
  obtain ⟨_|⟨r,d⟩,he,cover⟩ := h p
  · exact absent he
  · have eq : p r = d := cover _ rfl
    apply miss r
    rw [eq,visible]
    exact he

theorem realization (R D : Type) [Fintype R] [Fintype D] :
    Realizes (sample R D) vis hit := by
  intro n hn F i
  constructor
  · intro miss
    change i ∉ close n F at miss
    have out : i ∉ F := fun hi => miss (((sample R D).closed hn).ext _ hi)
    have val : Valid n F := by
      by_contra h
      simp [close,h] at miss
    let t := F.toFinset.image some
    have cnt : t.card = F.ncard := by
      unfold t
      rw [card_image_of_injective _ (Option.some_injective _)]
      exact (Set.ncard_eq_toFinset_card' _).symm
    rcases val with top|lt|⟨eq,r,whole⟩
    · exact False.elim (out (top ▸ Set.mem_univ _))
    · refine ⟨insert none t,card_insert_le _ _ |>.trans (by omega),?_,?_,?_⟩
      · exact fun p => ⟨none,mem_insert_self _ _,fun _ eq => by contradiction⟩
      · intro x hx
        simpa [visible,t] using hx
      · simpa [visible,t] using out
    · refine ⟨t,by omega,?_,?_,?_⟩
      · intro p
        refine ⟨some (r,p r),?_,?_⟩
        · exact mem_image.mpr ⟨_,Set.mem_toFinset.mpr (whole (show (r,p r) ∈ block r from rfl)),rfl⟩
        · intro x hx
          rw [← Option.some.inj hx]
      · intro x hx
        simpa [visible,t] using hx
      · simpa [visible,t] using out
  · rintro ⟨s,size,h,sub,out⟩ inside
    have val : Valid n (join vis s) := by
      rcases lt_or_eq_of_le ((spent s).1.trans size) with lt|eq
      · exact Or.inr (Or.inl lt)
      · exact Or.inr (Or.inr ⟨eq,legal_whole s h (fun he =>
          (lt_irrefl _ (eq ▸ ((spent s).2 he).trans_le size)))⟩)
    have bigger : i ∈ close n (join vis s) := ((sample R D).closed hn).mono sub inside
    rw [fixed.mpr val] at bigger
    exact out bigger

theorem upper (R D : Type) [Fintype R] [Fintype D] [Nonempty D] (L : ℕ) :
    Ambient (sample R D) (R → D) L := by
  apply (ambient_minimum _ L).mpr
  exact extract (realization _ _) (Or.inl inferInstance)

variable {U : E → Set (R × D)} {M : E → Set G}

theorem one (model : Realizes (sample R D) U M) (hd : 3 ≤ Fintype.card D)
    {e : E} {i : R × D} (out : i ∉ U e) : (U e).Subsingleton := by
  have v : close 2 (U e) = U e := by
    have h := allowed model e 1 (by exact Nat.zero_lt_one) (by exact Nat.zero_lt_succ _) ∅
      (((sample R D).closed (n := 1) (by exact Nat.zero_lt_one)).empty)
    rw [Set.empty_union] at h
    exact h
  rcases fixed.mp v with top|lt|⟨eq,r,whole⟩
  · exact False.elim (out (top ▸ Set.mem_univ _))
  · exact Set.ncard_le_one_iff_subsingleton.mp (by omega)
  · have le := Set.ncard_le_ncard whole
    rw [block_size] at le
    omega

theorem rows [Nontrivial R] (model : Realizes (sample R D) U M)
    (hd : 3 ≤ Fintype.card D) (r : R) :
    ∃ f : D → E, (∀ d, U (f d) = {(r,d)}) ∧ ∀ g, ∃ d, g ∈ M (f d) := by
  obtain ⟨r',ne⟩ := exists_ne r
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  let i : R × D := (r',Classical.arbitrary D)
  have hn : (sample R D).live (Fintype.card D) := show 0 < Fintype.card D by omega
  have outside : i ∉ close (Fintype.card D) (block r) := by
    rw [fixed.mpr (Or.inr (Or.inr ⟨block_size r,⟨r,Set.Subset.rfl⟩⟩))]
    exact ne
  obtain ⟨s,sz,cover,sub,out⟩ := (model _ hn (block r) i).mp outside
  have each (d : D) : ∃ e ∈ s, U e = {(r,d)} := by
    obtain ⟨e,he,mem⟩ := sub (show (r,d) ∈ block r from rfl)
    have thin := one model hd (show i ∉ U e from fun inside => out ⟨e,he,inside⟩)
    exact ⟨e,he,Set.Subset.antisymm (fun _ h => thin h mem) (Set.singleton_subset_iff.mpr mem)⟩
  choose f hf eq using each
  have inj : Function.Injective f := by
    intro d d' e
    have h := eq d
    rw [e,eq d'] at h
    simpa using h.symm
  have same : univ.image f = s := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun d _ => hf d))
    simpa [card_image_of_injective _ inj] using sz
  refine ⟨f,eq,?_⟩
  intro g
  obtain ⟨e,he,mem⟩ := cover g
  rw [← same] at he
  obtain ⟨d,_,rfl⟩ := mem_image.mp he
  exact ⟨d,mem⟩

theorem lower [Nontrivial R] [Fintype G] (model : Realizes (sample R D) U M)
    (hd : 3 ≤ Fintype.card D) : Fintype.card D ^ Fintype.card R ≤ Fintype.card G := by
  choose f hf cover using rows model hd
  choose assign hassign using fun (g : G) (r : R) => cover r g
  have sur : Function.Surjective assign := by
    intro p
    let F := (univ : Finset (R × D)).filter fun x => p x.1 ≠ x.2
    let letter (x : R × D) := f x.1 x.2
    have shape : join U (F.image letter) = (F : Set (R × D)) := by
      rw [join_image]
      ext x
      simp [join,letter,hf]
    have ne : F.Nonempty := by
      let _ : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      let r := Classical.arbitrary R
      obtain ⟨d,h⟩ := exists_ne (p r)
      exact ⟨(r,d),mem_filter.mpr ⟨mem_univ _,h.symm⟩⟩
    have miss (r : R) : (r,p r) ∉ F := by simp [F]
    have illegal : ¬ Legal M (F.image letter) := by
      intro h
      have hn : (sample R D).live F.card := card_pos.mpr ne
      have cut : close F.card (F : Set (R × D)) = (F : Set (R × D)) := by
        rw [← shape]
        exact legal_cut model hn card_image_le h
      rcases fixed.mp cut with top|lt|⟨_,r,whole⟩
      · exact miss (Classical.arbitrary R) (show _ ∈ (F : Set (R × D)) by rw [top];trivial)
      · simp at lt
      · exact miss r (whole (show (r,p r) ∈ block r from rfl))
    unfold Legal at illegal
    push Not at illegal
    obtain ⟨g,missed⟩ := illegal
    refine ⟨g,?_⟩
    funext r
    by_contra ne'
    have mem : (r,assign g r) ∈ F := mem_filter.mpr ⟨mem_univ _,Ne.symm ne'⟩
    exact missed ⟨_,mem_image_of_mem letter mem,hassign g r⟩
  simpa [Fintype.card_fun] using Fintype.card_le_of_surjective assign sur

/-- The lower bound applies to any ambient space, even without a
coatomisticity assumption. The upper bound achieves all the extra
coatomisticity guarantees simultaneously. -/
theorem exact_cost (R D : Type) [Fintype R] [Fintype D] [Nontrivial R]
    (hd : 3 ≤ Fintype.card D) (L : ℕ) :
    (∃ (G : Type) (_ : Fintype G), Fintype.card G = Fintype.card D ^ Fintype.card R ∧
      Ambient (sample R D) G L) ∧
    ∀ (G W : Type) (_ : Fintype G) (C : Set W → Set W) (v : R × D → W) (g : G → W),
      Readout (sample R D) C v g → Fintype.card D ^ Fintype.card R ≤ Fintype.card G := by
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  refine ⟨⟨R → D,inferInstance,Fintype.card_fun,upper R D L⟩,?_⟩
  intro G W _ C v g read
  exact lower ((readout_iff read.1 (cut_generates read.1) read.2.1 _).mp read) hd

end Graviterra.History.Blocks

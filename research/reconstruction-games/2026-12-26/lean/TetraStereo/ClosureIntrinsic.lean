module
public import TetraStereo.ClosurePermanence

@[expose] public section
/-!
# Graviterra • The intrinsic permanent closure

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

An arbitrary normalized finite closure has a canonical permanent part.
Anti-exchange is stated before quotienting, with mutual singleton
inference as the only possible exception.
-/

noncomputable section
namespace Graviterra.Capped
open Finset
open scoped Classical
variable {V D : Type} {C : Set V → Set V} {A B F : Set V} {i j : V}

def permanent (C : Set V → Set V) (A : Set V) := {i | Obstacle C i A}

def Anti (C : Set V → Set V) :=
  ∀ (A : Set V) (i j : V), i ∉ C A → j ∉ C A →
    i ∈ C (insert j A) → j ∈ C (insert i A) → i ∈ C {j} ∧ j ∈ C {i}

theorem contained (cl : Closed C) (h : i ∈ permanent C A) : i ∈ C A := by
  by_contra miss
  obtain ⟨B,sub,⟨a,ha⟩,obs⟩ := h
  exact obs (C A) (cl.idem A) miss (sub.trans ((cl.ext A).trans
    ((Set.subset_insert _ _).trans (cl.ext _)))) a ha (cl.ext _ (sub ha))

theorem forced (cl : Closed C) (mem : i ∈ C {j}) (hj : j ∈ A) : i ∈ permanent C A := by
  refine ⟨{j},Set.singleton_subset_iff.mpr hj,Set.singleton_nonempty _,?_⟩
  intro F fix miss _ a ha
  rw [Set.mem_singleton_iff.mp ha]
  intro h
  have big := cl.mono (Set.singleton_subset_iff.mpr h) mem
  rw [fix] at big
  contradiction

theorem preserved (cl : Closed C) (j : V) : permanent C {j} = C {j} :=
  Set.Subset.antisymm (fun _ => contained cl) (fun _ h => forced cl h rfl)

theorem permanent_closed (cl : Closed C) : Closed (permanent C) where
  empty := Set.Subset.antisymm (fun _ h => by
    have mem := contained cl h
    rw [cl.empty] at mem
    exact mem) (Set.empty_subset _)
  ext X a h := forced cl (cl.ext _ rfl) h
  mono sub _ h := by
    obtain ⟨B,ba,ne,obs⟩ := h
    exact ⟨B,ba.trans sub,ne,obs⟩
  idem A := by
    refine Set.Subset.antisymm ?_ (fun a h => forced cl (cl.ext _ rfl) h)
    intro i h
    obtain ⟨B,sub,⟨b,hb⟩,obs⟩ := h
    have chooseB (x : B) := sub x.property
    choose T ht using fun x : B => (show Obstacle C x.val A from chooseB x)
    let U := {a | ∃ x, a ∈ T x}
    refine ⟨U,?_,?_,?_⟩
    · rintro a ⟨x,ha⟩
      exact (ht x).1 ha
    · obtain ⟨a,ha⟩ := (ht ⟨b,hb⟩).2.1
      exact ⟨a,⟨b,hb⟩,ha⟩
    · intro F fix miss inc a ha
      have all : B ⊆ C (insert i F) := by
        intro x hx
        have hx' := contained cl (show x ∈ permanent C (C (insert i F)) from
          ⟨T ⟨x,hx⟩,fun y hy => inc ⟨⟨x,hx⟩,hy⟩,(ht _).2⟩)
        rwa [cl.idem] at hx'
      obtain ⟨x,ha⟩ := ha
      have out := obs F fix miss all x.val x.property
      by_cases small : T x ⊆ C (insert x.val F)
      · exact (ht x).2.2 F fix out small a ha
      · obtain ⟨y,hy,no⟩ := Set.not_subset.mp small
        have larger : i ∉ C (insert x.val F) := by
          intro inside
          have big := cl.mono (Set.insert_subset inside
            ((Set.subset_insert _ _).trans (cl.ext _))) (inc ⟨x,hy⟩)
          rw [cl.idem] at big
          exact no big
        exact False.elim (obs _ (cl.idem _) larger
          (all.trans (cl.mono (Set.insert_subset (Set.mem_insert _ _)
            ((Set.subset_insert _ _).trans ((cl.ext _).trans (Set.subset_insert _ _))))))
          _ x.property (cl.ext _ (Set.mem_insert _ _)))

theorem exchange (cl : Closed C) (oi : i ∉ permanent C A)
    (hi : i ∈ permanent C (insert j A)) (hj : j ∈ permanent C (insert i A)) :
    i ∈ permanent C {j} := by
  obtain ⟨B,sub,ne,obs⟩ := hi
  have mem : j ∈ B := by
    by_contra no
    exact oi ⟨B,fun a h => (sub h).resolve_left (fun eq => no (eq ▸ h)),ne,obs⟩
  by_cases small : B ⊆ {j}
  · exact ⟨B,small,ne,obs⟩
  obtain ⟨T,subT,neT,obT⟩ := hj
  exfalso
  apply oi
  refine ⟨(B \ {j}) ∪ (T \ {i}),?_,?_,?_⟩
  · rintro x (h|h)
    · exact (sub h.1).resolve_left h.2
    · exact (subT h.1).resolve_left h.2
  · obtain ⟨x,hx,no⟩ := Set.not_subset.mp small
    exact ⟨x,Or.inl ⟨hx,no⟩⟩
  · intro F fix miss inc a ha
    have tc : T ⊆ C (insert i F) := by
      intro x hx
      by_cases eq : x = i
      · rw [eq]
        exact cl.ext _ (Set.mem_insert _ _)
      · exact inc (Or.inr ⟨hx,eq⟩)
    have big : j ∈ C (insert i F) := by
      have h := contained cl (show j ∈ permanent C (C (insert i F)) from ⟨T,tc,neT,obT⟩)
      rwa [cl.idem] at h
    have bc : B ⊆ C (insert i F) := by
      intro x hx
      by_cases eq : x = j
      · rwa [eq]
      · exact inc (Or.inl ⟨hx,eq⟩)
    have noJ := obs F fix miss bc j mem
    have raise : i ∈ C (insert j F) := by
      by_contra under
      have lift : C (insert i F) ⊆ C (insert i (C (insert j F))) :=
        cl.mono (Set.insert_subset (Set.mem_insert _ _)
          ((Set.subset_insert _ _).trans ((cl.ext _).trans (Set.subset_insert _ _))))
      exact obs _ (cl.idem _) under (bc.trans lift) j mem (cl.ext _ (Set.mem_insert _ _))
    have tc' : T ⊆ C (insert j F) := by
      have lift := cl.mono (Set.insert_subset raise
        ((Set.subset_insert j F).trans (cl.ext _)))
      rw [cl.idem] at lift
      exact tc.trans lift
    rcases ha with ha|ha
    · exact obs F fix miss bc _ ha.1
    · exact obT F fix noJ tc' _ ha.1

theorem permanent_anti (cl : Closed C) : Anti (permanent C) :=
  fun _ _ _ oi oj hi hj => ⟨exchange cl oi hi hj,exchange cl oj hj hi⟩

theorem fixed_iff [Finite V] (cl : Closed C) : permanent C = C ↔ Anti C := by
  constructor
  · intro eq
    simpa only [eq] using permanent_anti cl
  · intro anti
    ext X a
    refine ⟨contained cl,?_⟩
    intro mem
    by_cases single : ∃ b ∈ X, a ∈ C {b}
    · obtain ⟨b,hb,h⟩ := single
      exact forced cl h hb
    refine ⟨X,Set.Subset.rfl,?_,?_⟩
    · by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h,cl.empty] at mem
      contradiction
    · intro F fix miss within _ _ _
      obtain ⟨Y,sub⟩ := extend (i := a) ⟨F,fix⟩ miss
      obtain ⟨b,hb,out⟩ := outside cl mem Y.property.1 Y.property.2.1
      have up : a ∈ C (insert b Y.val) := by
        by_contra no
        exact out (Y.property.2.2 _ ((Set.subset_insert _ _).trans (cl.ext _)) (cl.idem _) no
          (cl.ext _ (Set.mem_insert _ _)))
      have down : b ∈ C (insert a Y.val) :=
        cl.mono (Set.insert_subset (Set.mem_insert _ _) (sub.trans (Set.subset_insert _ _))) (within hb)
      exact single ⟨b,hb,(anti Y.val a b (by rw [Y.property.1];exact Y.property.2.1)
        (by rw [Y.property.1];exact out) up down).1⟩

theorem idempotent [Finite V] (cl : Closed C) :
    permanent (permanent C) = permanent C :=
  (fixed_iff (permanent_closed cl)).mpr (permanent_anti cl)

end Graviterra.Capped

module
public import TetraStereo.ClosureMixed

@[expose] public section
/-!
# Graviterra • Composition, clipping and saturated corners

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.History
open Graviterra.Capped Finset
open scoped Classical
variable {W E Q : Type} {C : Q → Set W → Set W} {b : Q → ℕ} {A : Set W} {i : W}

theorem packs [DecidableEq E] (s : Finset E) {m n : ℕ} (size : s.card ≤ m*n) :
    ∃ t : Finset {r : Finset E // r.card ≤ n}, t.card ≤ m ∧ t.biUnion Subtype.val = s := by
  have le : Fintype.card {e // e ∈ s} ≤ Fintype.card (Fin m × Fin n) := by simpa
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let r (j : Fin m) := s.attach.filter (fun x => (f x).1 = j)
  have card (j : Fin m) : ((r j).image Subtype.val).card ≤ n := by
    have inj : Set.InjOn (fun x => (f x).2) ↑(r j) := by
      intro x hx y hy eq
      exact f.injective (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq)
    apply card_image_le.trans
    rw [← card_image_of_injOn inj]
    simpa using card_le_univ ((r j).image fun x => (f x).2)
  let u (j : Fin m) : {r : Finset E // r.card ≤ n} := ⟨_,card j⟩
  refine ⟨univ.image u,card_image_le.trans (by simp),?_⟩
  ext e
  constructor
  · intro h
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact x.property
  · intro he
    let x : {e // e ∈ s} := ⟨e,he⟩
    let j := (f x).1
    exact mem_biUnion.mpr ⟨u j,mem_image_of_mem _ (mem_univ _),
      mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_attach _ _,rfl⟩,rfl⟩⟩

theorem compose {F : Set W → Set W} (cl : Closed F) (m n : ℕ) :
    Power (Power F n) m = Power F (m*n) := by
  let H := {r : Finset (Cut F) // r.card ≤ n}
  let U (r : H) : Set W := join Subtype.val r.val
  have gen : Generates (Power F n) U := by
    intro X a
    rw [powered cl (cut_generates cl)]
    exact ⟨fun ⟨r,h,s⟩ => ⟨⟨r,h⟩,s⟩,fun ⟨r,s⟩ => ⟨_,r.property,s⟩⟩
  have flat (t : Finset H) : join U t = join Subtype.val (t.biUnion Subtype.val) := by
    ext x
    simp only [join,U,Set.mem_ofPred,mem_biUnion]
    grind
  ext X a
  apply not_iff_not.mp
  rw [powered (power_closed F n) gen,powered cl (cut_generates cl)]
  constructor
  · rintro ⟨t,sz,h⟩
    have bound : (t.biUnion Subtype.val).card ≤ m*n := calc
      _ ≤ ∑ r ∈ t, r.val.card := card_biUnion_le
      _ ≤ ∑ _ ∈ t, n := sum_le_sum fun r _ => r.property
      _ = t.card * n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ sz
    rw [flat] at h
    exact ⟨_,bound,h⟩
  · rintro ⟨s,sz,h⟩
    obtain ⟨t,le,eq⟩ := packs s sz
    refine ⟨t,le,?_⟩
    rw [flat]
    rw [← eq] at h
    exact h

theorem mixed_closed (C : Q → Set W → Set W) (b : Q → ℕ) : Closed (Mixed C b) where
  empty := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a h
    exact h ⟨fun _ => ∅,by simp [Cost],Set.empty_subset _,by simp [Total,join]⟩
  ext _ _ ha h := h.elim fun _ ⟨_,inc,out⟩ => out (inc ha)
  mono sub _ h := fun ⟨t,cost,inc,out⟩ => h ⟨t,cost,sub.trans inc,out⟩
  idem X := by
    have ext (Y : Set W) : Y ⊆ Mixed C b Y :=
      fun _ hy h => h.elim fun _ ⟨_,inc,out⟩ => out (inc hy)
    refine Set.Subset.antisymm ?_ (ext _)
    intro a h
    rintro ⟨t,cost,inc,out⟩
    exact h ⟨t,cost,fun y hy => by_contra fun miss => hy ⟨t,cost,inc,miss⟩,out⟩

variable [Fintype W]

theorem trim (U : E → Set W) (s : Finset E) :
    ∃ r : Finset E, r ⊆ s ∧ r.card ≤ Fintype.card W ∧ join U r = join U s := by
  let X := {a // a ∈ join U s}
  choose f hf using fun a : X => (show ∃ e ∈ s, a.val ∈ U e from a.property)
  have sub : univ.image f ⊆ s := by
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact (hf x).1
  refine ⟨univ.image f,sub,card_image_le.trans (Fintype.card_subtype_le _),
    Set.Subset.antisymm (join_mono U sub) ?_⟩
  intro a ha
  let x : X := ⟨a,ha⟩
  exact ⟨f x,mem_image_of_mem _ (mem_univ _),(hf x).2⟩

theorem clip {M : ℕ} (le : Fintype.card W ≤ M) :
    Mixed C b = Mixed C (fun q => min (b q) M) := by
  ext X a
  constructor
  · rintro h ⟨t,sz,inc,out⟩
    exact h ⟨t,fun q => (sz q).trans (min_le_left _ _),inc,out⟩
  · rintro h ⟨t,sz,inc,out⟩
    choose r sub small eq using fun q => trim Subtype.val (t q)
    have e : Total (fun _ => Subtype.val) r = Total (fun _ => Subtype.val) t := by
      ext; simp only [Total,Set.mem_ofPred,eq]
    apply h
    refine ⟨r,fun q => le_min ((card_le_card (sub q)).trans (sz q)) ((small q).trans le),?_⟩
    rw [e]
    exact ⟨inc,out⟩


theorem corner (cl : ∀ q, Closed (C q)) (full : ∀ q, 0 < b q → Fintype.card W ≤ b q) :
    i ∈ Mixed C b A ↔ ∃ a ∈ A, ∀ q, 0 < b q → i ∈ C q {a} := by
  constructor
  · intro h
    by_contra! out
    let t (q : Q) : Finset (Cut (C q)) := univ.filter fun z => 0 < b q ∧ i ∉ z.val
    choose r sub small eq using fun q => trim Subtype.val (t q)
    have cost : Cost b r := by
      intro q
      by_cases pos : 0 < b q
      · exact (small q).trans (full _ pos)
      · exact (card_le_card (sub q)).trans (by simp [t,pos])
    apply h
    refine ⟨r,cost,?_,?_⟩
    · intro a ha
      obtain ⟨q,pos,miss⟩ := out a ha
      refine ⟨q,?_⟩
      rw [eq q]
      exact ⟨⟨C q {a},(cl q).idem _⟩,mem_filter.mpr ⟨mem_univ _,pos,miss⟩,
        (cl q).ext _ (Set.mem_singleton _)⟩
    · rintro ⟨q,z,hz,hi⟩
      exact (mem_filter.mp (sub q hz)).2.2 hi
  · rintro ⟨a,ha,forces⟩ ⟨t,cost,inc,out⟩
    obtain ⟨q,z,hz,mem⟩ := inc ha
    have sub : {a} ⊆ z.val := Set.singleton_subset_iff.mpr mem
    have inZ := (cl q).mono sub
      (forces q ((card_pos.mpr ⟨z,hz⟩).trans_le (cost q)))
    rw [z.property] at inZ
    exact out ⟨q,z,hz,inZ⟩

theorem corner_single (cl : ∀ q, Closed (C q))
    (full : ∀ q, 0 < b q → Fintype.card W ≤ b q) :
    i ∈ Mixed C b A ↔ ∃ a ∈ A, i ∈ Mixed C b {a} := by
  simp only [corner cl full,Set.mem_singleton_iff,exists_eq_left]

end Graviterra.History

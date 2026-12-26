module
public import TetraStereo.ClosureAmbient
public import TetraStereo.ClosurePermanence

@[expose] public section
/-!
# Graviterra • Mixed powers and Pareto word comparisons

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A support records which letters occurred, separately for each type.
The predicate Win can be existential over words with given support.
We only use necessary or sufficient comparisons invariant under repeats.
-/

noncomputable section
namespace Graviterra.History
open Graviterra.Capped Finset
open scoped Classical
variable {V W Q : Type} {D : Q → Type} {E : Type} {C : Q → Set W → Set W}
variable {b : Q → ℕ} {A : Set W} {i : W}

def Cost (b : Q → ℕ) (t : ∀ q, Finset (D q)) := ∀ q, (t q).card ≤ b q

def Total (U : ∀ q, D q → Set W) (t : ∀ q, Finset (D q)) : Set W :=
  {x | ∃ q, x ∈ join (U q) (t q)}

def Mixed (C : Q → Set W → Set W) (b : Q → ℕ) (A : Set W) : Set W :=
  {i | ¬ ∃ t : ∀ q, Finset (Cut (C q)), Cost b t ∧
    A ⊆ Total (fun _ => Subtype.val) t ∧ i ∉ Total (fun _ => Subtype.val) t}

theorem mixed_iff (cl : ∀ q, Closed (C q)) {U : ∀ q, D q → Set W}
    (gen : ∀ q, Generates (C q) (U q)) :
    i ∉ Mixed C b A ↔ ∃ t : ∀ q, Finset (D q), Cost b t ∧ A ⊆ Total U t ∧ i ∉ Total U t := by
  unfold Mixed
  rw [Set.mem_ofPred,not_not]
  constructor
  · rintro ⟨s,sz,sub,out⟩
    have pick (q : Q) : ∃ t : Finset (D q), t.card ≤ b q ∧
        join Subtype.val (s q) ⊆ join (U q) t ∧ i ∉ join (U q) t := by
      apply (powered (cl q) (gen q) _ _ _).mp
      apply (powered (cl q) (cut_generates (cl q)) _ _ _).mpr
      exact ⟨s q,sz q,Set.Subset.rfl,fun h => out ⟨q,h⟩⟩
    choose t size inc exclude using pick
    refine ⟨t,size,?_,?_⟩
    · intro a ha
      obtain ⟨q,hq⟩ := sub ha
      exact ⟨q,inc q hq⟩
    · rintro ⟨q,hq⟩
      exact exclude q hq
  · rintro ⟨s,sz,sub,out⟩
    let f (q : Q) (d : D q) : Cut (C q) := ⟨U q d,generator_closed (cl q) (gen q) d⟩
    refine ⟨fun q => (s q).image (f q),fun q => card_image_le.trans (sz q),?_⟩
    have eq : Total (fun q => (Subtype.val : Cut (C q) → Set W)) (fun q => (s q).image (f q)) =
        Total U s := by ext; simp [Total,join,f]
    rw [eq]
    exact ⟨sub,out⟩

theorem strongest {C : Set W → Set W} {s : W → E → ℝ} (coat : Coatomistic C)
    (model : Models C s) (out : i ∉ C A) :
    ∃ d, (∀ a, s a d ≤ s i d) ∧ (∀ a ∈ A, s a d < s i d) := by
  obtain ⟨Y,sub,miss,fix,maxi⟩ := coat.2 A i out
  obtain ⟨d,strict⟩ := probe model (show i ∉ C Y by rwa [fix])
  refine ⟨d,?_,fun a ha => strict a (sub ha)⟩
  have top : C (insert i Y) = Set.univ := by
    by_contra proper
    have eq := maxi _ (coat.1.idem _) ((Set.subset_insert i Y).trans (coat.1.ext _)) proper
    exact miss (eq ▸ (coat.1.ext _ (Set.mem_insert _ _)))
  intro a
  exact through model strict (show a ∈ C (insert i Y) by rw [top];trivial)

variable {s : ∀ q, W → D q → ℝ}

def BeatsSome (s : ∀ q, W → D q → ℝ) (A : Set W) (i : W) (t : ∀ q, Finset (D q)) :=
  ∀ a ∈ A, ∃ q, ∃ d ∈ t q, s q a d < s q i d

def Unopposed (s : ∀ q, W → D q → ℝ) (i : W) (t : ∀ q, Finset (D q)) :=
  ∀ q, ∀ d ∈ t q, ∀ a, s q a d ≤ s q i d

theorem necessary (cl : ∀ q, Closed (C q)) (model : ∀ q, Models (C q) (s q))
    {t : ∀ q, Finset (D q)} (cost : Cost b t) (beats : BeatsSome s A i t) :
    i ∉ Mixed C b A := by
  let F (q : Q) (d : D q) := {x | s q x d < s q i d}
  have fix (q : Q) (d : D q) : C q (F q d) = F q d := by
    refine Set.Subset.antisymm ?_ ((cl q).ext _)
    intro x hx
    obtain ⟨y,hy,h⟩ := (model q _ _).mp hx d
    exact h.trans_lt hy
  let f (q : Q) (d : D q) : Cut (C q) := ⟨F q d,fix q d⟩
  intro h
  apply h
  refine ⟨fun q => (t q).image (f q),fun q => card_image_le.trans (cost q),?_,?_⟩
  · intro a ha
    obtain ⟨q,d,mem,lt⟩ := beats a ha
    exact ⟨q,_,mem_image_of_mem (f q) mem,lt⟩
  · rintro ⟨q,e,he,inside⟩
    obtain ⟨d,_,rfl⟩ := mem_image.mp he
    exact lt_irrefl (s q i d) inside

theorem letter_set {C : Set W → Set W} {s : W → E → ℝ} (coat : Coatomistic C)
    (model : Models C s) {n : ℕ} (t : Finset (Cut C)) (size : t.card ≤ n)
    (out : i ∉ join Subtype.val t) :
    ∃ r : Finset E, r.card ≤ n ∧ (0 < n → r.Nonempty) ∧
      (∀ d ∈ r, ∀ a, s a d ≤ s i d) ∧ ∀ a ∈ join Subtype.val t, ∃ d ∈ r, s a d < s i d := by
  by_cases ne : t.Nonempty
  · have pick (z : {x // x ∈ t}) : ∃ d, (∀ a, s a d ≤ s i d) ∧
        ∀ a ∈ z.val.val, s a d < s i d := by
      apply strongest coat model
      rw [z.val.property]
      exact fun inside => out ⟨_,z.property,inside⟩
    choose f top strict using pick
    refine ⟨t.attach.image f,card_image_le.trans (by simpa),?_,?_,?_⟩
    · intro _
      obtain ⟨z,hz⟩ := ne
      exact ⟨_,mem_image_of_mem f (mem_attach t ⟨z,hz⟩)⟩
    · intro d hd
      obtain ⟨z,_,rfl⟩ := mem_image.mp hd
      exact top z
    · rintro a ⟨z,hz,ha⟩
      exact ⟨_,mem_image_of_mem f (mem_attach t ⟨z,hz⟩),strict _ a ha⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    by_cases pos : 0 < n
    · obtain ⟨d,hd,_⟩ := strongest coat model (show i ∉ C ∅ by simp [coat.1.empty])
      exact ⟨{d},by simp;omega,by simp,by simpa using hd,by simp [join]⟩
    · exact ⟨∅,by simp,fun h => False.elim (pos h),by simp,by simp [join]⟩

theorem sufficient_mixed (coat : ∀ q, Coatomistic (C q))
    (model : ∀ q, Models (C q) (s q)) (out : i ∉ Mixed C b A) :
    ∃ t : ∀ q, Finset (D q), Cost b t ∧ (∀ q, 0 < b q → (t q).Nonempty) ∧
      BeatsSome s A i t ∧ Unopposed s i t := by
  obtain ⟨t,sz,sub,avoid⟩ :=
    (mixed_iff (fun q => (coat q).1) (fun q => cut_generates (coat q).1)).mp out
  choose f size ne top strict using fun q => letter_set (coat q) (model q) (t q) (sz q)
    (show i ∉ join Subtype.val (t q) from fun h => avoid ⟨q,h⟩)
  refine ⟨f,size,ne,?_,top⟩
  intro a ha
  obtain ⟨q,hq⟩ := sub ha
  exact ⟨q,strict q a hq⟩

/-- BLOCKS §1. The symbol Win can quantify over all admissible ordered words
with the given support. For sufficiency one can use each letter once.
The strict comparison is pointwise against all rivals, with no uniform gap. -/
theorem pareto (coat : ∀ q, Coatomistic (C q))
    (model : ∀ q, Models (C q) (s q)) (active : ∃ q, 0 < b q)
    (Win : (∀ q, Finset (D q)) → Prop)
    (need : ∀ t, Cost b t → Win t → BeatsSome s A i t)
    (give : ∀ t, Cost b t → (∃ q, (t q).Nonempty) → BeatsSome s A i t →
      Unopposed s i t → Win t) :
    i ∉ Mixed C b A ↔ ∃ t, Cost b t ∧ Win t := by
  constructor
  · intro out
    obtain ⟨t,cost,ne,beats,top⟩ := sufficient_mixed coat model out
    obtain ⟨q,hq⟩ := active
    exact ⟨t,cost,give t cost ⟨q,ne q hq⟩ beats top⟩
  · rintro ⟨t,cost,h⟩
    exact necessary (fun q => (coat q).1) model cost (need t cost h)

def binary (C : Set W → Set W) (i : W) (z : Cut C) : ℝ := if i ∈ z.val then 0 else 1

theorem realizes_binary {C : Set W → Set W} (cl : Closed C) : Models C (binary C) := by
  intro X i
  constructor
  · intro inside z
    by_cases hz : X ⊆ z.val
    · have h := cl.mono hz inside
      rw [z.property] at h
      have ne : X.Nonempty := by
        by_contra miss
        rw [Set.not_nonempty_iff_eq_empty.mp miss,cl.empty] at inside
        contradiction
      obtain ⟨a,ha⟩ := ne
      exact ⟨a,ha,by simp [binary,h,hz ha]⟩
    · obtain ⟨a,ha,out⟩ := Set.not_subset.mp hz
      exact ⟨a,ha,by simp [binary,out];split <;> norm_num⟩
  · intro h
    by_contra out
    obtain ⟨a,ha,le⟩ := h ⟨C X,cl.idem X⟩
    simp [binary,out,cl.ext X ha] at le
    linarith

theorem fastest (cl : ∀ q, Closed (C q)) (active : ∃ q, 0 < b q) :
    i ∉ Mixed C b A ↔
      ∃ t : ∀ q, Finset (Cut (C q)), Cost b t ∧ (∃ q, (t q).Nonempty) ∧
      BeatsSome (fun q => binary (C q)) A i t ∧ Unopposed (fun q => binary (C q)) i t := by
  constructor
  · intro out
    obtain ⟨t,sz,sub,avoid⟩ :=
      (mixed_iff cl (fun q => cut_generates (cl q))).mp out
    by_cases ne : ∃ q, (t q).Nonempty
    · have miss (q : Q) (z : Cut (C q)) (hz : z ∈ t q) : i ∉ z.val :=
        fun inside => avoid ⟨q,z,hz,inside⟩
      refine ⟨t,sz,ne,?_,?_⟩
      · intro a ha
        obtain ⟨q,z,hz,h⟩ := sub ha
        exact ⟨q,z,hz,by simp [binary,miss q z hz,h]⟩
      · intro q z hz a
        simp [binary,miss q z hz]
        split <;> norm_num
    · have empty : A = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        intro a ha
        obtain ⟨q,z,hz,_⟩ := sub ha
        exact ne ⟨q,z,hz⟩
      let f (q : Q) : Finset (Cut (C q)) := if 0 < b q then {⟨∅,(cl q).empty⟩} else ∅
      obtain ⟨q,hq⟩ := active
      refine ⟨f,?_,⟨q,by simp [f,hq]⟩,by simp [BeatsSome,empty],?_⟩
      · intro j
        unfold f
        split <;> simp; omega
      · intro j z hz a
        by_cases h : 0 < b j
        · simp [f,h] at hz
          rw [hz]
          simp [binary]
        · simp [f,h] at hz
  · rintro ⟨t,sz,_,beats,_⟩
    exact necessary cl (fun q => realizes_binary (cl q)) sz beats

theorem single (C : Set W → Set W) (cl : Closed C) (n : ℕ) :
    Mixed (fun _ : Unit => C) (fun _ => n) = Power C n := by
  ext X a
  apply not_iff_not.mp
  rw [mixed_iff (fun _ => cl) (fun _ => cut_generates cl),powered cl (cut_generates cl)]
  constructor
  · rintro ⟨t,sz,sub,out⟩
    exact ⟨t (),sz (),fun _ h => (sub h).choose_spec,fun h => out ⟨(),h⟩⟩
  · rintro ⟨t,sz,sub,out⟩
    exact ⟨fun _ => t,fun _ => sz,fun _ h => ⟨(),sub h⟩,fun h => out h.choose_spec⟩

end Graviterra.History

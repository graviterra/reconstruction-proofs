module
public import TetraStereo.ClosureCell

@[expose] public section
/-!
# Graviterra • Product feature systems at arbitrary addresses

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.History.Cell
open Graviterra.Capped Finset
open scoped Classical
variable {Q J : Type} {k r : J → Q → ℕ} {b : Q → ℕ}

abbrev Point (k r : J → Q → ℕ) := ∀ j, Label (k j) (r j)
abbrev Letter (k r : J → Q → ℕ) (q : Q) := ∀ j, Feat (k j) (r j) q
abbrev Plan (k r : J → Q → ℕ) := ∀ j, Tests (k j) (r j)
abbrev Batch (k r : J → Q → ℕ) := ∀ q, Finset (Letter k r q)

def lost (q : Q) (e : Letter k r q) : Set (Point k r) :=
  {a | ¬ ∀ j, e j ∈ support (a j) q}
def inputs (k r : J → Q → ℕ) (q : Q) := hull (Set.range (lost (k := k) (r := r) q))
def baseline (k r : J → Q → ℕ) : Point k r := fun j => center (k j) (r j)
def region (T : Plan k r) : Set (Point k r) := {x | ∀ j, x j ∈ Box (T j)}
def Ready (b : Q → ℕ) (T : Plan k r) := ∀ j, Full b (T j)
def render (t : Batch k r) : Plan k r := fun j q => (t q).image fun e => e j

variable {t : Batch k r} {T : Plan k r} {x : Point k r}
theorem projects : x ∈ region (render t) ↔ x ∉ Total lost t := by
  constructor
  · rintro h ⟨q,e,he,out⟩
    exact out (fun j => h j q (mem_image_of_mem (fun e : Letter k r q => e j) he))
  · intro h j q e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    exact not_not.mp (show ¬ (∀ j, d j ∈ support (x j) q) → False from
      fun miss => h ⟨q,d,hd,miss⟩) j

variable (sizes : ∀ j, Sizes (k j) (r j))
include sizes

theorem inputs_closed (q : Q) : Closed (inputs k r q) := by
  have empty : inputs k r q ∅ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x
    have pick (j : J) : ∃ e, e ∈ support (x j) q :=
      card_pos.mp (by rw [size (sizes j)];exact (sizes j).pos q)
    choose f hf using pick
    exact (generated (lost q) _ x).mpr ⟨f,Set.empty_subset _,not_not.mpr hf⟩
  exact ⟨empty,hull_ext _,fun sub _ hx Y hy yz => hx _ hy (sub.trans yz),fun X => Set.Subset.antisymm
      (fun _ hx Y hy sub => hx _ hy fun _ hz => hz _ hy sub) (hull_ext _ _)⟩

theorem refine (cost : Cost b t) (hx : x ∈ region (render t)) :
    ∃ U : Plan k r, Ready b U ∧ x ∈ region U ∧ region U ⊆ region (render t) := by
  have pick (j : J) (q : Q) : ∃ u : Finset (Feat (k j) (r j) q), render t j q ⊆ u ∧
      u ⊆ support (x j) q ∧ u.card = min (b q) (r j q) := by
    have inc := hx j q
    apply exists_subsuperset_card_eq inc
    · exact le_min (card_image_le.trans (cost q))
        ((card_le_card inc).trans (size (sizes j) _ _).le)
    · rw [size (sizes j)];exact min_le_right _ _
  choose U sub inside full using pick
  exact ⟨U,full,inside,fun y hy j q => (sub j q).trans (hy j q)⟩

theorem synchronize (ready : Ready b T) :
    ∃ t : Batch k r, Cost b t ∧ render t = T := by
  have pick (j : J) (q : Q) :
      ∃ f : Fin (b q) → Feat (k j) (r j) q, univ.image f = T j q := by
    by_cases pos : 0 < b q
    · obtain ⟨f,hf⟩ := History.pad _ (card_pos.mp (by rw [ready j q];exact lt_min pos ((sizes j).pos q)))
        ((ready j q).le.trans (min_le_left _ _))
      exact ⟨f,by ext e;simpa only [mem_image] using Finset.ext_iff.mp hf e⟩
    · have zero : b q = 0 := by omega
      have empty : T j q = ∅ := card_eq_zero.mp (by rw [ready j q,zero];simp)
      rw [zero,empty]
      exact ⟨Fin.elim0,by simp⟩
  choose f eq using pick
  refine ⟨fun q => univ.image (fun i j => f j q i),fun q => card_image_le.trans (by simp),?_⟩
  funext j q
  simp only [render,image_image]
  exact eq j q

theorem escape {A : Set (Point k r)} :
    x ∉ Mixed (inputs k r) b A ↔
    ∃ T : Plan k r, Ready b T ∧ x ∈ region T ∧ ∀ a ∈ A, a ∉ region T := by
  rw [mixed_iff (inputs_closed sizes) (fun q => generated (lost q))]
  constructor
  · rintro ⟨t,cost,inc,out⟩
    obtain ⟨U,ready,hx,sub⟩ := refine sizes cost (projects.mpr out)
    exact ⟨U,ready,hx,fun _ ha mem => projects.mp (sub mem) (inc ha)⟩
  · rintro ⟨U,ready,hx,avoid⟩
    obtain ⟨t,cost,rfl⟩ := synchronize sizes ready
    exact ⟨t,cost,fun _ ha => not_not.mp (fun h => avoid _ ha (projects.mpr h)),projects.mp hx⟩

end Graviterra.History.Cell

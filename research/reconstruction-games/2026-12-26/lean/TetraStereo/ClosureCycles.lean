module
public import TetraStereo.ClosureAntichain
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section
/-!
# Graviterra • Cycles for the simultaneous delay theorem

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A group is a minimal nonface, or a pair consisting of an isolated owner
and the dummy. Each rival chooses at most one incidence per group.
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Finset
open scoped Classical

variable {P : Type} {K : Set (Set P)}

structure Complex (K : Set (Set P)) : Prop where
  empty : ∅ ∈ K
  single : ∀ i, {i} ∈ K
  down : ∀ {X Y}, X ⊆ Y → Y ∈ K → X ∈ K

def Forbidden (K : Set (Set P)) (X : Set P) :=
  X.Nontrivial ∧ X ∉ K ∧ (∀ Y, X ⊆ Y → Y ∉ K) ∧ ∀ Y, Y ⊆ X → Y ∉ K → X ⊆ Y

def Component (K : Set (Set P)) (F : Set (Option P)) :=
  (∃ X, Forbidden K X ∧ F = some '' X) ∨
  ∃ i, (¬ ∃ X, Forbidden K X ∧ i ∈ X) ∧ F = {none,some i}

abbrev Group (K : Set (Set P)) :=
  {F : Set (Option P) // F.Nontrivial ∧ (∀ X ∈ K, ¬ F ⊆ some '' X) ∧ Component K F}
abbrev Inc (K : Set (Set P)) :=
  {p : Group K × Option P // p.2 ∈ p.1.val}

def grp (v : Inc K) := v.val.1
def own (v : Inc K) := v.val.2
def atMost (I : Set (Inc K)) :=
  ∀ v ∈ I, ∀ w ∈ I, grp v = grp w → v = w

abbrev Rival (K : Set (Set P)) := {I : Set (Inc K) // atMost I}
abbrev Label (K : Set (Set P)) := P ⊕ Rival K

def rivals (K : Set (Set P)) : Set (Label K) := Set.range Sum.inr

def solo (v : Inc K) : Rival K := ⟨{v},by simp [atMost]⟩

theorem inc_eq {v w : Inc K} (g : grp v = grp w) (o : own v = own w) : v = w :=
  Subtype.ext (Prod.ext g o)

theorem fromForbidden (cx : Complex K) {X : Set P} (out : Forbidden K X) :
    ∃ g : Group K, g.val = some '' X := by
  refine ⟨⟨some '' X,out.1.image (Option.some_injective _),?_,Or.inl ⟨X,out,rfl⟩⟩,rfl⟩
  intro Y hY sub
  exact out.2.1 (cx.down ((Set.image_subset_image_iff (Option.some_injective _)).mp sub) hY)

theorem includes (i : P) : ∃ v : Inc K, own v = some i := by
  by_cases mem : ∃ X, Forbidden K X ∧ i ∈ X
  · obtain ⟨X,fr,hi⟩ := mem
    have exclusion : ∀ Y ∈ K, ¬ some '' X ⊆ some '' Y := by
      intro Y hy inc
      exact fr.2.1 (by
        have sub := (Set.image_subset_image_iff (Option.some_injective _)).mp inc
        exact False.elim (fr.2.2.1 Y sub hy))
    let g : Group K := ⟨_,fr.1.image (Option.some_injective _),exclusion,Or.inl ⟨X,fr,rfl⟩⟩
    exact ⟨⟨(g,some i),Set.mem_image_of_mem some hi⟩,rfl⟩
  · let F : Group K :=
      ⟨{none,some i},⟨none,by simp,some i,by simp,by simp⟩,(fun X _ sub => by
        obtain ⟨x,_,eq⟩ := sub (show none ∈ ({none,some i} : Set (Option P)) by simp)
        contradiction),Or.inr ⟨i,mem,rfl⟩⟩
    exact ⟨⟨(F,some i),by simp [F]⟩,rfl⟩

variable [Fintype P]

theorem nonface (cx : Complex K) {X : Set P} (out : X ∉ K) :
    ∃ g : Group K, g.val ⊆ some '' X := by
  let S := {Y : Set P | Y ⊆ X ∧ Y ∉ K}
  obtain ⟨Y,⟨inc,miss⟩,small⟩ := S.toFinite.exists_minimal ⟨X,Set.Subset.rfl,out⟩
  have nontriv : Y.Nontrivial := by
    by_contra h
    have thin := Set.not_nontrivial_iff.mp h
    rcases Y.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact miss cx.empty
    · exact miss (cx.down (fun _ h => thin h hx) (cx.single x))
  have forbidden : Forbidden K Y :=
    ⟨nontriv,miss,(fun _ sub yes => miss (cx.down sub yes)),fun U sub no => small (show U ∈ S from ⟨sub.trans inc,no⟩) sub⟩
  obtain ⟨g,hg⟩ := fromForbidden cx forbidden
  exact ⟨g,by rw [hg];exact Set.image_mono inc⟩

theorem exists_rotate (g : Group K) : ∃ f : Equiv.Perm (Option P), f.IsCycleOn g.val := by
  obtain ⟨f,hf,_⟩ := g.val.toFinset.exists_cycleOn
  exact ⟨f,by simpa only [Set.coe_toFinset] using hf⟩

def rot (g : Group K) := (exists_rotate g).choose
theorem cyclic (g : Group K) : (rot g).IsCycleOn g.val := (exists_rotate g).choose_spec

def step (v : Inc K) : Inc K :=
  ⟨(grp v,rot (grp v) (own v)),(cyclic (grp v)).1.mapsTo v.property⟩

@[simp] theorem step_group (v : Inc K) : grp (step v) = grp v := rfl

@[simp] theorem step_diff (v : Inc K) : own (step v) ≠ own v :=
  (cyclic (grp v)).apply_ne (grp v).property.1 v.property

theorem apart (v : Inc K) {I : Rival K} (h : v ∈ I.val) : step v ∉ I.val :=
  fun h' => step_diff v (congrArg own (I.property _ h' _ h rfl))

theorem reset {X : Set P} (hX : X ∈ K) (v : Inc K) :
    ∃ n : ℕ, own (step^[n] v) ∉ some '' X := by
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp ((grp v).property.2.1 X hX)
  obtain ⟨n,eq⟩ := (cyclic (grp v)).exists_pow_eq' (grp v).val.toFinite v.property ha
  have it (m : ℕ) : grp (step^[m] v) = grp v ∧
      own (step^[m] v) = (rot (grp v) ^ m) (own v) := by
    induction m with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',step_group,pow_succ']
      refine ⟨ih.1,?_⟩
      change rot (grp (step^[n] v)) (own (step^[n] v)) = _
      rw [ih.1,ih.2]
      rfl
  change (rot (grp v) ^ n) (own v) = a at eq
  exact ⟨n,by rw [(it n).2,eq];exact out⟩

def High (i : P) (w : Inc K) := ∃ v : Inc K, own v = some i ∧ step v = w

theorem next_high {v : Inc K} {i : P} (h : own v = some i) : High i (step v) :=
  ⟨v,h,rfl⟩

theorem disjoint {v : Inc K} {i : P} (h : own v = some i) : ¬ High i v := by
  rintro ⟨w,hw,rfl⟩
  exact step_diff w (h.trans hw.symm)

theorem one_high (i : P) : atMost {v : Inc K | High i v} := by
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ eq
  exact congrArg step (inc_eq eq (hv.trans hw.symm))

def highRival (i : P) : Rival K := ⟨{v | High i v},one_high i⟩

def switched (i : P) (v : Inc K) : Rival K :=
  ⟨insert v {w | High i w ∧ grp w ≠ grp v},by
    intro a ha b hb eq
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · rfl
    · exact False.elim (hb.2 eq.symm)
    · exact False.elim (ha.2 eq)
    · exact one_high i a ha.1 b hb.1 eq⟩

end Graviterra.Cycles

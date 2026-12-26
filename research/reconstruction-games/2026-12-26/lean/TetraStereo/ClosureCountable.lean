module
public import TetraStereo.ClosureShadow

@[expose] public section
/-!
# Graviterra • Arbitrary loss of rigidity on countable labels and probes

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.History.Sample
open Graviterra.Capped Finset Cell
open scoped Classical
variable {W Q D : Type} {C : Q → Set W → Set W} {F : Set (Q → ℕ)}

def Presentable (P : Set W → Set W) :=
  ∃ (D : Type) (_ : Countable D) (s : W → D → ℝ), Models P s

theorem small_model [Countable D] {P : Set W → Set W} (cl : Closed P) {U : D → Set W}
    (gen : Generates P U) : Presentable P := by
  let g (d : D) : Cut P := ⟨_,generator_closed cl gen d⟩
  refine ⟨D,inferInstance,fun a d => binary P a (g d),?_⟩
  intro X i
  constructor
  · exact fun h d => (realizes_binary cl _ _).mp h (g d)
  · intro h
    by_contra out
    obtain ⟨d,sub,no⟩ := (gen _ _).mp out
    obtain ⟨a,ha,le⟩ := h d
    simp [binary,g,sub ha,no] at le
    linarith

variable [Fintype Q]

def View (F : Set (Q → ℕ)) :=
  ∃ (V : Type) (_ : Countable V) (P : Q → Set V → Set V) (o : V),
    (∀ q, Coatomistic (P q) ∧ Presentable (P q)) ∧ Bad P = F ∧
      (∀ b, Presentable (Mixed P b)) ∧ (∀ b, b ∉ F → Coatomistic (Mixed P b)) ∧
      (∀ b ∈ F, ∃ (D : Type) (_ : Countable D), FailureAt (Mixed P b) o D)

/-- A general countable downwards transfer of these rigidity and failure certificates.
There is no cardinality bound on the original ambient space or the original alphabets. -/
theorem downward (o : W) (cl : ∀ q, Closed (C q)) (exempt : Exempts F)
    (good : ∀ b, b ∉ F → Coatomistic (Mixed C b))
    (bad : ∀ b ∈ F, SplitAt (Mixed C b) o) : View F := by
  have pick (b : F) : ∃ X, Witness (Mixed C b.val) o X := bad _ b.property
  choose X hx using pick
  let B : Set W := insert o (⋃ b, X b)
  have count : B.Countable :=
    (Set.countable_iUnion fun b => (hx b).1.countable).insert o
  let seed : Set (Tok C) := (Sum.inl '' B) ∪
    Set.range (fun q => tag (C := C) q ⟨∅,(cl q).empty⟩)
  have incl : B ⊆ people seed := fun _ h => Or.inl ⟨_,h,rfl⟩
  have ct : seed.Countable := (count.image _).union (Set.countable_range _)
  obtain ⟨A,ca,inA,sat⟩ := complete ct ⟨o,incl (Set.mem_insert _ _)⟩
  have sub : B ⊆ people A := incl.trans (Set.preimage_mono inA)
  let target : people A := ⟨o,sub (Set.mem_insert _ _)⟩
  have zero : seedZero A :=
    fun q => ⟨⟨⟨∅,(cl q).empty⟩,inA (Or.inr ⟨q,rfl⟩)⟩,rfl⟩
  have peopleCt : Countable (people A) :=
    (show (people A).Countable from ca.preimage Sum.inl_injective).to_subtype
  have decks : ∀ q, Countable (deck A q) := fun q => (small_deck ca q).to_subtype
  have trials : ∀ b, Countable (Trials A b) := fun _ => ct_trials ca
  have unk (b) (out : b ∉ F) := coat_shadow zero sat (good _ out)
  have marked (b) (yes : b ∈ F) : FailureAt (Mixed (shadow A) b) target (Trials A b) := by
    let j : F := ⟨b,yes⟩
    have inX : X j ⊆ people A := fun _ h => sub (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))
    exact split_failure (mixed_closed _ _) (generated_shadow zero)
      (split_shadow zero sat (o := target) inX (hx j))
  refine ⟨people A,peopleCt,shadow A,target,?_,?_,?_,unk,fun b yes => ⟨_,trials b,marked b yes⟩⟩
  · intro q
    constructor
    · rw [← unit_address (shadow_closed zero) q]
      exact unk _ (exempt q)
    · let _ := decks q
      exact small_model (shadow_closed zero q) (generated (trace A q))
  · ext b
    exact ⟨fun h => by_contra fun out => h (rigid_of_coat (unk b out)),
      fun yes => failure_not_rigid (marked b yes)⟩
  · intro b
    let _ := trials b
    exact small_model (mixed_closed _ _) (generated_shadow zero)

theorem all_addresses (positive : ∀ b ∈ F, ∃ q, 0 < b q) (exempt : Exempts F) :
    View F := by
  let k (j : F) := j.val
  let r (j : F) (q : Q) := k j q + 1
  have sizes (j : F) : Sizes (k j) (r j) := by
    obtain ⟨q,pos⟩ := positive _ j.property
    exact ⟨fun _ => Nat.succ_pos _,fun _ => Nat.le_succ _,fun _ => le_rfl,q,pos,Nat.lt_succ_self _⟩
  apply downward (baseline k r) (inputs_closed sizes) exempt
  · intro b miss
    apply unmarked sizes
    intro j h
    have eq : b = j.val := by
      funext q
      change b q = k j q
      have m : min (b q) (k j q+1) = k j q := h q
      omega
    exact miss (eq.symm ▸ j.property)
  · intro b yes
    exact marked_split sizes ⟨b,yes⟩ (fun q => min_eq_left (Nat.le_succ _))

end Graviterra.History.Sample

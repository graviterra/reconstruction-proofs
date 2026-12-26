module
public import TetraStereo.ClosureRigidity

@[expose] public section
/-!
# Graviterra • Classification of all finite sets of nonrigid summary addresses

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.History.Cell
open Graviterra.Capped Finset
open scoped Classical
variable {Q W : Type} {b : Q → ℕ} {C : Q → Set W → Set W}
variable {M : ℕ} {F : Set (Q → ℕ)}

def axis (q j : Q) : ℕ := if j = q then 1 else 0

theorem unit_address (cl : ∀ q, Closed (C q)) (q : Q) : Mixed C (axis q) = C q := by
  ext A x
  apply not_iff_not.mp
  rw [mixed_iff cl (fun j => cut_generates (cl j))]
  constructor
  · rintro ⟨t,cost,sub,out⟩
    have inc : A ⊆ join Subtype.val (t q) := by
      intro a ha
      obtain ⟨j,z,hz,h⟩ := sub ha
      have pos := (card_pos.mpr ⟨z,hz⟩).trans_le (cost j)
      have eq : j = q := by by_contra ne;simp [axis,ne] at pos
      subst j
      exact ⟨z,hz,h⟩
    by_cases ne : (t q).Nonempty
    · obtain ⟨z,hz⟩ := ne
      have eq : t q = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hz)
        (by simpa [axis] using cost q)).symm
      have contained : A ⊆ z.val := by simpa [eq,join] using inc
      exact (cut_generates (cl q) _ _).mpr ⟨z,contained,fun h => out ⟨q,z,hz,h⟩⟩
    · have empty : A = ∅ := by simpa [join,not_nonempty_iff_eq_empty.mp ne] using inc
      simp [empty,(cl q).empty]
  · intro out
    let z : Cut (C q) := ⟨C q A,(cl q).idem _⟩
    let t : ∀ j, Finset (Cut (C j)) := Function.update (fun _ => ∅) q {z}
    refine ⟨t,?_,?_,?_⟩
    · intro j
      by_cases eq : j = q
      · subst j;simp [t,axis]
      · simp [t,eq]
    · exact fun a h => ⟨q,z,by simp [t],(cl q).ext _ h⟩
    · rintro ⟨j,y,hy,h⟩
      by_cases eq : j = q
      · subst j;simp [t] at hy
        subst y
        exact out h
      · simp [t,eq] at hy

def truncate (M : ℕ) (b : Q → ℕ) (q : Q) := min (b q) M

structure Shape (F : Set (Q → ℕ)) (M : ℕ) : Prop where
  big : 2 ≤ M
  clipped : ∀ b, b ∈ F ↔ truncate M b ∈ F
  interior : ∀ b ∈ F, ∃ q, 0 < b q ∧ b q < M

def Exempts (F : Set (Q → ℕ)) := ∀ q, axis q ∉ F
def Bad (C : Q → Set W → Set W) := {b | ¬ Rigid (Mixed C b)}

theorem necessary_shape [Fintype W] (cl : ∀ q, Closed (C q)) :
    Shape (Bad C) (max 2 (Fintype.card W)) := by
  let M := max 2 (Fintype.card W)
  refine ⟨le_max_left _ _,?_,?_⟩
  · intro b
    have eq : Mixed C b = Mixed C (truncate M b) := clip (le_max_right _ _)
    change ¬ Rigid (Mixed C b) ↔ ¬ Rigid (Mixed C (truncate M b));rw [eq]
  · intro b bad
    by_contra! h
    have full : ∀ q, 0 < b q → Fintype.card W ≤ b q :=
      fun q pos => (le_max_right _ _).trans (h q pos)
    exact bad (rigid_singleton (fun _ _ => (corner_single cl full).mp))

theorem necessary_exempts (coat : ∀ q, Coatomistic (C q)) : Exempts (Bad C) := by
  intro q h
  apply h
  rw [unit_address (fun j => (coat j).1)]
  exact rigid_of_coat (coat _)

abbrev Index (F : Set (Q → ℕ)) (M : ℕ) :=
  {f : Q → Fin (M+1) // (fun q => (f q).val) ∈ F}

def address (j : Index F M) (q : Q) := (j.val q).val
def radii (j : Index F M) (q : Q) := min (address j q+1) M

theorem radius_sizes (sh : Shape F M) (j : Index F M) : Sizes (address j) (radii j) := by
  have bound (q : Q) : address j q ≤ M := Nat.le_of_lt_succ (j.val q).isLt
  have two := sh.big
  obtain ⟨q,pos,le⟩ := sh.interior (address j) j.property
  exact ⟨fun j => lt_min (Nat.succ_pos _) (by omega),fun i => le_min (by omega) (bound i),
    fun i => min_le_left _ _,q,pos,lt_min (by omega) le⟩

theorem characterized (sh : Shape F M) (b : Q → ℕ) :
    b ∈ F ↔ ∃ j : Index F M, Match (address j) (radii j) b := by
  rw [sh.clipped b]
  constructor
  · intro hb
    let j : Index F M := ⟨fun q => ⟨truncate M b q,Nat.lt_succ_of_le (min_le_right _ _)⟩,hb⟩
    refine ⟨j,fun q => ?_⟩
    simp only [radii,address,j,truncate]
    omega
  · rintro ⟨j,matchj⟩
    have eq : truncate M b = address j := by
      funext q
      have step := matchj q
      unfold radii at step
      unfold truncate
      omega
    rw [eq]
    exact j.property

variable [Fintype Q]

theorem realize_finite (sh : Shape F M) :
    ∃ (V : Type) (_ : Fintype V) (P : Q → Set V → Set V) (o : V),
      (∀ q, Closed (P q)) ∧ Bad P = F ∧
      (∀ b, b ∉ F → Coatomistic (Mixed P b)) ∧
      (∀ b ∈ F, ∃ (D : Type) (_ : Fintype D), FailureAt (Mixed P b) o D) ∧
      (Exempts F → ∀ q, Coatomistic (P q)) := by
  let I := Index F M
  let k := address (F := F) (M := M)
  let r := radii (F := F) (M := M)
  let h : ∀ j : I, Sizes (k j) (r j) := radius_sizes sh
  let P := inputs k r
  have good (b : Q → ℕ) (out : b ∉ F) : Coatomistic (Mixed P b) :=
    unmarked h (fun j eq => out ((characterized sh b).mpr ⟨j,eq⟩))
  have bad (b : Q → ℕ) (inside : b ∈ F) :
      FailureAt (Mixed P b) (baseline k r) (GoodBox k r b) := by
    obtain ⟨j,hj⟩ := (characterized sh b).mp inside
    exact split_failure (mixed_closed _ _) (generated_product h) (marked_split h j hj)
  refine ⟨Point k r,inferInstance,P,baseline k r,inputs_closed h,?_,good,?_,?_⟩
  · ext b
    exact ⟨fun hb => by_contra fun out => hb (rigid_of_coat (good b out)),
      fun hb => failure_not_rigid (bad b hb)⟩
  · exact fun b hb => ⟨_,inferInstance,bad b hb⟩
  · intro exempt q
    unfold P
    rw [← unit_address (inputs_closed h) q]
    exact good _ (exempt q)

theorem classify :
    (∃ (V : Type) (_ : Fintype V) (P : Q → Set V → Set V),
      (∀ q, Coatomistic (P q)) ∧ Bad P = F) ↔ (∃ M, Shape F M) ∧ Exempts F := by
  constructor
  · rintro ⟨V,_,P,coat,rfl⟩
    exact ⟨⟨_,necessary_shape (fun q => (coat q).1)⟩,necessary_exempts coat⟩
  · rintro ⟨⟨M,shape⟩,exempt⟩
    obtain ⟨V,_,P,_,_,eq,_,_,coat⟩ := realize_finite shape
    exact ⟨V,inferInstance,P,coat exempt,eq⟩

theorem classify_arbitrary :
    (∃ (V : Type) (_ : Fintype V) (P : Q → Set V → Set V),
      (∀ q, Closed (P q)) ∧ Bad P = F) ↔ ∃ M, Shape F M := by
  constructor
  · rintro ⟨V,_,P,cl,rfl⟩
    exact ⟨_,necessary_shape cl⟩
  · rintro ⟨M,shape⟩
    obtain ⟨V,_,P,_,cl,eq,_⟩ := realize_finite shape
    exact ⟨V,inferInstance,P,cl,eq⟩

end Graviterra.History.Cell

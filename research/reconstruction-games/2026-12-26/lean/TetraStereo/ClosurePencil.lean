module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Graviterra • Exact worst realization at a fixed score cap

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A positive difference of the target against a designated rival must be at least
one. No normalization is imposed on other differences. We compare the whole
set of feasible budgets so that an infinite first win is included.
-/

noncomputable section
namespace Graviterra.Capped
open Finset
open scoped Classical
variable {V D E : Type} {C : Set V → Set V} {i : V} {A : Set V} {r : ℝ}

/-- A normalized closure on the labels. -/
structure Closed (C : Set V → Set V) : Prop where
  empty : C ∅ = ∅
  ext : ∀ X, X ⊆ C X
  mono : ∀ {X Y}, X ⊆ Y → C X ⊆ C Y
  idem : ∀ X, C (C X) = C X

/-- Exact observational meaning of a one-letter inference. -/
def Models (C : Set V → Set V) (s : V → D → ℝ) : Prop :=
  ∀ X i, i ∈ C X ↔ ∀ d, ∃ a ∈ X, s i d ≤ s a d

structure Admits (C : Set V → Set V) (i : V) (A : Set V) (r : ℝ) (s : V → D → ℝ) : Prop where
  model : Models C s
  bounds : ∀ a d, 0 ≤ s a d ∧ s a d ≤ 1 + r
  unit : ∀ a ∈ A, ∀ d, s a d < s i d → s a d + 1 ≤ s i d

/-- Rows index rivals, columns index letters. -/
def Feasible [Fintype D] (A : Set V) (M : V → D → ℝ) (b : V → ℝ) (N : ℕ) : Prop :=
  ∃ x : D → ℕ, (∑ d, x d) ≤ N ∧ ∀ a ∈ A, b a ≤ ∑ d, (x d : ℝ) * M a d

def benefit (s : V → D → ℝ) (i : V) (a : V) (d : D) := s i d - s a d

/-- Allow deletion of useless columns and repeated use of a single replacement. -/
theorem transfer [Fintype D] [Fintype E] {M : V → D → ℝ} {H : V → E → ℝ}
    (h : ∀ d, (∀ a ∈ A, M a d ≤ 0) ∨ ∃ e, ∀ a ∈ A, M a d ≤ H a e)
    {b : V → ℝ} {N : ℕ} (hx : Feasible A M b N) : Feasible A H b N := by
  obtain ⟨x,cost,win⟩ := hx
  have rep (d : D) : ∃ w : E → ℕ, (∑ e, w e) ≤ x d ∧
      ∀ a ∈ A, (x d : ℝ) * M a d ≤ ∑ e, (w e : ℝ) * H a e := by
    rcases h d with hd|⟨k,hk⟩
    · refine ⟨fun _ => 0, by simp, ?_⟩
      intro a ha
      simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (x d)) (hd a ha)
    · refine ⟨fun e => if e = k then x d else 0, by simp, ?_⟩
      intro a ha
      simpa [ite_mul] using mul_le_mul_of_nonneg_left (hk a ha)
        (Nat.cast_nonneg (α := ℝ) (x d))
  choose w hw1 hw2 using rep
  refine ⟨fun e => ∑ d, w d e, ?_, ?_⟩
  · rw [sum_comm]
    exact le_trans (sum_le_sum fun d _ => hw1 d) cost
  · intro a ha
    refine le_trans (win a ha) ?_
    simp only [Nat.cast_sum, sum_mul]
    rw [sum_comm (s := (univ : Finset E))]
    exact sum_le_sum fun d _ => hw2 d a ha

abbrev Cut (C : Set V → Set V) := {Z : Set V // C Z = Z}

def Pole (C : Set V → Set V) (i : V) (X : Set V) : Prop :=
  C X = X ∧ i ∉ X ∧ ∀ Y, X ⊆ Y → C Y = Y → i ∉ Y → Y ⊆ X

abbrev Poles (C : Set V → Set V) (i : V) := {X : Set V // Pole C i X}

def coeff (C : Set V → Set V) (i : V) (r : ℝ) (a : V) (X : Set V) : ℝ :=
  if a ∈ X then 1 else if a ∈ C (insert i X) then 0 else -r

def pencil (C : Set V → Set V) (i : V) (r : ℝ) (a : V) (X : Poles C i) :=
  coeff C i r a X.val

def worst (C : Set V → Set V) (i : V) (r : ℝ) (a : V) (Z : Cut C) : ℝ :=
  if a ∈ Z.val then 0 else if a ∈ C (insert i Z.val) then 1 else 1 + r

theorem extend [Finite V] (Z : Cut C) (hz : i ∉ Z.val) :
    ∃ X : Poles C i, Z.val ⊆ X.val := by
  let S : Set (Set V) := {X | Z.val ⊆ X ∧ C X = X ∧ i ∉ X}
  obtain ⟨X, ⟨sub,hx,hi⟩,maximal⟩ :=
    S.toFinite.exists_maximal ⟨Z.val, Set.Subset.rfl, Z.property, hz⟩
  exact ⟨⟨X,hx,hi,fun Y hxy hy hiy =>
    maximal (show Y ∈ S from ⟨sub.trans hxy, hy, hiy⟩) hxy⟩,sub⟩

theorem outside (cl : Closed C) {X Z : Set V} {a : V} (mem : a ∈ C X)
    (fix : C Z = Z) (miss : a ∉ Z) : ∃ y ∈ X, y ∉ Z := by
  by_contra! h
  have sub : X ⊆ Z := fun x hx => h x hx
  exact miss (fix ▸ cl.mono sub mem : a ∈ Z)

theorem admissible (cl : Closed C) (i : V) (A : Set V) (hr : 0 ≤ r) :
    Admits C i A r (worst C i r) := by
  have top (Z : Cut C) : i ∈ C (insert i Z.val) := cl.ext _ (Set.mem_insert _ _)
  constructor
  · intro X a
    constructor
    · intro mem Z
      by_cases z : a ∈ Z.val
      · obtain ⟨y, hy, _⟩ := outside cl mem cl.empty (Set.notMem_empty a)
        refine ⟨y,hy,?_⟩
        simp only [worst, ite_eq_left z]
        split_ifs <;> linarith
      by_cases h : a ∈ C (insert i Z.val)
      · obtain ⟨y, hy, yout⟩ := outside cl mem Z.property z
        refine ⟨y,hy,?_⟩
        simp only [worst, ite_eq_right z, ite_eq_right yout, ite_eq_left h]
        split_ifs <;> linarith
      obtain ⟨y,hy,yout⟩ := outside cl mem (cl.idem _) h
      have ny : y ∉ Z.val := fun hyz => yout (cl.ext _ (Or.inr hyz))
      exact ⟨y,hy,by simp [worst, z, h, ny, yout]⟩
    · intro cover
      obtain ⟨y,hy,lo⟩ := cover ⟨C X,cl.idem X⟩
      by_contra miss
      have inX := cl.ext X hy
      simp only [worst,ite_eq_right miss,ite_eq_left inX] at lo
      split_ifs at lo <;> linarith
  · intro a Z
    unfold worst
    split_ifs <;> constructor <;> linarith
  · intro a _ Z
    simp only [worst,ite_eq_left (top Z)]
    split_ifs <;> intro h <;> linarith

theorem worst_integral (C : Set V → Set V) (i : V) (r : ℕ) :
    ∀ a Z, ∃ n : ℕ, worst C i r a Z = (n : ℝ) := by
  intro a Z
  unfold worst
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1 + r, by simp⟩

theorem worst_to_pencil [Fintype V] (cl : Closed C) (hr : 0 ≤ r)
    {b : V → ℝ} {N : ℕ} (h : Feasible A (benefit (worst C i r) i) b N) :
    Feasible A (pencil C i r) b N := by
  apply transfer _ h
  intro Z
  by_cases hi : i ∈ Z.val
  · left
    intro a _
    have lo := ((admissible cl i A hr).bounds a Z).1
    simpa [benefit,worst,hi] using lo
  obtain ⟨X,sub⟩ := extend Z hi
  right
  refine ⟨X, ?_⟩
  intro a _
  have top : i ∈ C (insert i Z.val) := cl.ext _ (Set.mem_insert _ _)
  have inc : C (insert i Z.val) ⊆ C (insert i X.val) :=
    cl.mono (Set.insert_subset_insert sub)
  simp only [benefit,worst,pencil,coeff,ite_eq_right hi,ite_eq_left top]
  by_cases z : a ∈ Z.val
  · simp [z,sub z]
  by_cases hz : a ∈ C (insert i Z.val)
  · simp only [ite_eq_right z,ite_eq_left hz,ite_eq_left (inc hz)]
    split_ifs <;> linarith
  simp only [ite_eq_right z,ite_eq_right hz]
  split_ifs <;> linarith

theorem pencil_to_any [Fintype V] [Fintype D] {s : V → D → ℝ}
    (hr : 0 ≤ r) (adm : Admits C i A r s)
    {b : V → ℝ} {N : ℕ} (h : Feasible A (pencil C i r) b N) :
    Feasible A (benefit s i) b N := by
  apply transfer _ h
  intro X
  by_cases hits : ∃ a ∈ A, a ∈ X.val
  · obtain ⟨a0,aA,ax⟩ := hits
    have miss : i ∉ C X.val := by rw [X.property.1]; exact X.property.2.1
    rw [adm.model] at miss
    push Not at miss
    obtain ⟨d,low⟩ := miss
    right
    refine ⟨d, ?_⟩
    intro a ha
    by_cases x : a ∈ X.val
    · have gap := adm.unit a ha d (low a x)
      simp only [pencil,coeff,ite_eq_left x,benefit]
      linarith
    by_cases hX : a ∈ C (insert i X.val)
    · obtain ⟨z,hz,le⟩ := (adm.model _ _).mp hX d
      have zi : s z d ≤ s i d := by
        rcases hz with rfl|hz
        · exact le_rfl
        · exact le_of_lt (low z hz)
      simp only [pencil,coeff,ite_eq_right x,ite_eq_left hX,benefit]
      exact sub_nonneg.mpr (le.trans zi)
    · have gap := adm.unit a0 aA d (low a0 ax)
      have bot := (adm.bounds a0 d).1
      have top := (adm.bounds a d).2
      simp only [pencil,coeff,ite_eq_right x,ite_eq_right hX,benefit]
      linarith
  · left
    intro a ha
    have x : a ∉ X.val := fun h => hits ⟨a,ha,h⟩
    simp only [pencil,coeff,ite_eq_right x]
    split_ifs <;> linarith

/-- ONE, Proposition 1. This is equality at every budget, including cases
where no budget works, with arbitrary thresholds on the individual rows. -/
theorem robust_iff [Fintype V] (cl : Closed C) (hr : 0 ≤ r)
    (i : V) (A : Set V) (b : V → ℝ) (N : ℕ) :
    Feasible A (pencil C i r) b N ↔
    ∀ (D : Type) [Fintype D] [Nonempty D] (s : V → D → ℝ),
      Admits C i A r s → Feasible A (benefit s i) b N := by
  refine ⟨fun w _ _ _ _ a => pencil_to_any hr a w, ?_⟩
  intro h
  let _ : Nonempty (Cut C) := ⟨⟨∅,cl.empty⟩⟩
  exact worst_to_pencil cl hr (h _ _ (admissible cl i A hr))

theorem attained [Fintype V] (cl : Closed C) (hr : 0 ≤ r)
    (i : V) (A : Set V) (b : V → ℝ) (N : ℕ) :
    Feasible A (pencil C i r) b N ↔ Feasible A (benefit (worst C i r) i) b N :=
  ⟨pencil_to_any hr (admissible cl i A hr), worst_to_pencil cl hr⟩

theorem integral_iff [Fintype V] (cl : Closed C) (M : ℕ)
    (i : V) (A : Set V) (b : V → ℝ) (N : ℕ) :
    Feasible A (pencil C i M) b N ↔
    ∀ (D : Type) [Fintype D] [Nonempty D] (s : V → D → ℝ),
      Admits C i A M s → (∀ a d, ∃ n : ℕ, s a d = (n : ℝ)) →
      Feasible A (benefit s i) b N := by
  have hr := Nat.cast_nonneg (α := ℝ) M
  refine ⟨fun w _ _ _ _ a _ => pencil_to_any hr a w, ?_⟩
  intro h
  let _ : Nonempty (Cut C) := ⟨⟨∅,cl.empty⟩⟩
  exact worst_to_pencil cl hr (h _ _ (admissible cl i A hr) (worst_integral C i M))

end Graviterra.Capped

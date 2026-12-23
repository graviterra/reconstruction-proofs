module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Graviterra · The sharp error in a missed win
Michael J Reale, Ph.D. and ChatGPT Astra (AI).

A row is the score of a rival relative to the root. A prefix contains
all positive lengths through N. Each finite set counts distinct rows.
-/

noncomputable section
namespace Graviterra.MissedWin
open Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I]
  {N k t : ℕ} {V : Finset (I → ℝ)} {R A B : ℝ} {w : I → ℝ}

/-- Probability vectors. -/
def simplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- Frequencies obtained with between one and N letters. -/
def grid (I : Type*) [Fintype I] (N : ℕ) : Set (I → ℝ) :=
  {p | ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ ∃ a : I → ℕ, ∑ i, a i = m ∧ ∀ i, p i = a i / (m:ℝ)}

def score (v p : I → ℝ) := ∑ i, v i * p i

/-- A is the attained maximum of the minimum of the negated row scores. -/
def Peak (V : Finset (I → ℝ)) (D : Set (I → ℝ)) (A : ℝ) : Prop :=
  (∃ p ∈ D, ∀ v ∈ V, score v p ≤ -A) ∧
  (∀ p ∈ D, ∃ v ∈ V, -A ≤ score v p)

/-- Every row has oscillation at most R. -/
def Width (V : Finset (I → ℝ)) (R : ℝ) : Prop :=
  ∀ v ∈ V, ∀ i j, v i - v j ≤ R

def gap (d N : ℕ) : ℝ :=
  let k := min N (d / 2)
  (k:ℝ) * (d - (k:ℝ)) / (d * (N:ℝ))

theorem attained [Nonempty I] (ne : V.Nonempty) (hn : 0 < N) :
    (∃ A, Peak V (simplex I) A) ∧ ∃ B, Peak V (grid I N) B := by
  sorry

omit [DecidableEq I] in
theorem width_attained [Nonempty I] (ne : V.Nonempty) :
    ∃ R, Width V R ∧ ∃ v ∈ V, ∃ i j, v i - v j = R := by
  sorry

theorem sharp [Nonempty I] (hn : 0 < N) (width : Width V R)
    (ha : Peak V (simplex I) A) (hb : Peak V (grid I N) B) :
    0 ≤ A - B ∧ A - B ≤ R * gap (Fintype.card I) N ∧
      (2 ≤ Fintype.card I → 0 < R → A - B = R * gap (Fintype.card I) N →
        (Fintype.card I).choose (min N (Fintype.card I / 2)) ≤ V.card) := by
  sorry

def bit (T : Finset I) (i : I) : ℕ := if i ∈ T then 1 else 0

/-- Scores simplify to q(T) minus one of two thresholds, plus epsilon. -/
def row (N k : ℕ) (ε : ℝ) (a : I) (T : Finset I) (i : I) : ℝ :=
  bit T i - (if a ∈ T then 1 else (k:ℝ) / N) + ε

def design (N k : ℕ) (ε : ℝ) (a : I) : Finset (I → ℝ) :=
  (univ.powersetCard k).image (row N k ε a)

variable {ε : ℝ}

theorem center (a : I) (hn : 0 < N) (hk : k = min N (Fintype.card I / 2)) (ε : ℝ) :
    ∃ w ∈ simplex I, ∀ v ∈ design N k ε a, score v w = ε - gap (Fintype.card I) N := by
  sorry

theorem exactDesign (a : I) (hd : 2 ≤ Fintype.card I) (hn : 0 < N)
    (pos : 0 < ε) (small : ε < 1 / ((N:ℝ)*(N+1))) :
    let k := min N (Fintype.card I / 2)
    let V := design N k ε a
    Width V 1 ∧ (∃ v ∈ V, ∃ i j, v i - v j = 1) ∧
    V.card = (Fintype.card I).choose k ∧
    Peak V (simplex I) (gap (Fintype.card I) N - ε) ∧
    Peak V (grid I N) (-ε) ∧
    (∀ w ∈ grid I N, ∃ v ∈ V, 0 < score v w) ∧
    ∃ x : I → ℕ, (∑ i, x i) = N+1 ∧ ∀ v ∈ V,
      score v (fun i => (x i : ℝ)/(N+1)) < 0 := by
  sorry

theorem saturation (I : Type*) [Fintype I] [DecidableEq I] (hd : 2 ≤ Fintype.card I)
    (hn : 0 < N) (hr : 0 < R) :
    ∃ (V : Finset (I → ℝ)) (A B : ℝ),
      Width V R ∧ (∃ v ∈ V, ∃ i j, v i - v j = R) ∧
      V.card = (Fintype.card I).choose (min N (Fintype.card I / 2)) ∧
      Peak V (simplex I) A ∧ Peak V (grid I N) B ∧
      A - B = R * gap (Fintype.card I) N ∧ B < 0 ∧
      ∃ x : I → ℕ, (∑ i, x i) = N+1 ∧ ∀ v ∈ V,
        score v (fun i => (x i : ℝ)/(N+1)) < 0 := by
  sorry

/-- The root never beats all rows on any finite word. -/
def Hidden (V : Finset (I → ℝ)) : Prop :=
  ∀ N, ∀ p ∈ grid I N, ∃ v ∈ V, 0 ≤ score v p

/-- Every row has a deletion witness at some finite length. -/
def Essential (V : Finset (I → ℝ)) : Prop :=
  ∀ v ∈ V, ∃ N, ∃ p ∈ grid I N, ∀ u ∈ V, u ≠ v → score u p < 0

theorem permanent [Nonempty I] :
    Hidden V ↔ ∀ w ∈ simplex I, ∃ v ∈ V, 0 ≤ score v w := by
  sorry

theorem permanentBound [Nonempty I] (h : Hidden V) (ess : Essential V) :
    V.card ≤ Fintype.card I := by
  sorry

theorem permanentSupport [Nonempty I] (h : Hidden V) :
    ∃ U ⊆ V, Hidden U ∧ U.card ≤ Fintype.card I := by
  sorry

theorem permanentTight (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ V : Finset (I → ℝ), V.card = Fintype.card I ∧ Hidden V ∧
      ∀ v ∈ V, ∃ p ∈ grid I 1, ∀ u ∈ V, u ≠ v → score u p < 0 := by
  sorry

end Graviterra.MissedWin


namespace Graviterra.PrefixPanel
open Finset
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ}

abbrev Word (I : Type*) := (I → ℕ) × ℕ
abbrev Profile (I : Type*) := (I → ℝ) × ℝ

def cost (p : Word I) := (∑ i, p.1 i) + p.2
def offset (L : ℕ) (p : Word I) (i : I) : ℤ := (p.1 i : ℤ) - (L * p.2 : ℕ)
def dist (L : ℕ) (p : Word I) : ℕ := ∑ i, (offset L p i).natAbs
def top (L : ℕ) (p : Word I) : ℝ := max 0 ((dist L p : ℝ) - p.2)

/-- The usual linear scores in coordinates centered at the distinguished
    word. In raw coordinates the last entry is x.2 − L times the sum of x.1. -/
def val (L : ℕ) (x : Profile I) (p : Word I) : ℝ :=
  (∑ i, (offset L p i : ℝ)*x.1 i) + (p.2 : ℝ)*x.2

def Matches (L : ℕ) (E : Finset (Word I)) (X : Finset (Profile I)) : Prop :=
  (∀ p ∈ E, ∀ x ∈ X, val L x p ≤ top L p) ∧
  (∀ p ∈ E, ∃ x ∈ X, val L x p = top L p)

def forced (L : ℕ) (E : Finset (Word I)) : Prop :=
  ∀ X : Finset (Profile I), X.Nonempty → Matches L E X → 0 ∈ X

def middle (L : ℕ) : Word I := (fun _ => L,1)
def wing (L : ℕ) (i : I) (b : Bool) : Word I :=
  (fun j => if i = j then (if b then L+1 else L-1) else L,1)

def catalogue (I : Type*) [Fintype I] : Finset (Profile I) :=
  univ.image fun s : I → Bool => ((fun i => if s i then (1:ℝ) else -1),(-1:ℝ))

omit [DecidableEq I] in
theorem ordinary (x : Profile I) (p : Word I) (L : ℕ) :
    val L x p = (∑ i, (p.1 i:ℝ)*x.1 i) +
      (p.2:ℝ)*(x.2 - L * (∑ i, x.1 i)) := by
  sorry

omit [DecidableEq I] in
theorem realizes (E : Finset (Word I)) (L : ℕ) :
    Matches L E (insert 0 (catalogue I)) := by
  sorry

def required (I : Type*) [Fintype I] [DecidableEq I] (L : ℕ) : Finset (Word I) :=
  insert (middle L) (univ.image (fun x : I × Bool => wing L x.1 x.2))

theorem prefixSharp (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I]
    (L : ℕ) (hl : 3 ≤ L) :
    let N := Fintype.card I * L + 2
    let P := required I L
    P.card = 2*Fintype.card I + 1 ∧
    (∀ p ∈ P, 0 < cost p ∧ cost p ≤ N) ∧
    forced L P ∧
    ∀ E : Finset (Word I), (∀ p ∈ E, 0 < cost p ∧ cost p ≤ 2*N-5) →
      (forced L E ↔ P ⊆ E) := by
  sorry

end Graviterra.PrefixPanel

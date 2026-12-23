module
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Graviterra · Finite decoding before the rank threshold
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Finite panels containing the coordinate probes include every positive
budget. Competitors may use arbitrary real profiles. The polyhedron of
feasible profiles is generally unbounded.
-/

noncomputable section
namespace Graviterra.Decoder
open Finset
open scoped Classical

variable {D : Type} [Fintype D]

abbrev Profile (D : Type) := D → ℝ
abbrev Word (D : Type) := D → ℕ

def score (x : Profile D) (w : Word D) : ℝ := ∑ i, (w i:ℝ) * x i

def axis (j : D) : Word D := fun i => if i = j then 1 else 0

def budget (D : Type) [Fintype D] (N : ℕ) : Finset (Word D) :=
  (Fintype.piFinset (fun _ => range (N+1))).filter fun w => 0 < ∑ i, w i ∧ (∑ i, w i) ≤ N

def Axes (P : Finset (Word D)) := ∀ j, axis j ∈ P

def Feasible (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) : Prop :=
  ∀ w ∈ P, score x w ≤ H w

def active (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) :=
  P.filter fun w => score x w = H w

/-- A vertex is a feasible point that is not the midpoint of a
nontrivial feasible segment. -/
def Vertex (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) : Prop :=
  Feasible P H x ∧ ∀ a b, Feasible P H a → Feasible P H b → a+b=x+x → a=b

def Vertices (P : Finset (Word D)) (H : Word D → ℝ) (V : Finset (Profile D)) :=
  ∀ x, x ∈ V ↔ Vertex P H x

variable {P : Finset (Word D)} {H : Word D → ℝ} {V : Finset (Profile D)}
  {x y : Profile D} {w : Word D}

def expose (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) : Word D :=
  ∑ w ∈ active P H x, w

def lowered (x : Profile D) (i : D) : Profile D :=
  fun j => x j - if j = i then 1 else 0

def pool (V : Finset (Profile D)) (v : Profile D) :=
  V.erase v ∪ univ.image (lowered v)

def Hits (P : Finset (Word D)) (H : Word D → ℝ) (B : Finset (Profile D)) :=
  ∀ w ∈ P, ∃ x ∈ B, score x w = H w

def Matches (P : Finset (Word D)) (H : Word D → ℝ) (B : Finset (Profile D)) :=
  (∀ x ∈ B, Feasible P H x) ∧ Hits P H B

def Small (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) (B : Finset (Profile D)) :=
  B.card ≤ m ∧ Matches P H B

/-- The finite test τ(U) ≤ m. -/
def Test (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) (U : Finset (Profile D)) :=
  ∃ B ⊆ U, B.card ≤ m ∧ Hits P H B

def Forced (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) (x : Profile D) :=
  ∀ B, Small P H m B → x ∈ B

def Z (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) (V : Finset (Profile D)) :=
  V.filter fun x => ¬ Test P H m (pool V x)

variable {m : ℕ} {B U : Finset (Profile D)}

/-- Each profile that wins strictly on some word is indispensable. -/
def basis (B : Finset (Profile D)) :=
  B.filter fun x => ∃ w : Word D, ∀ y ∈ B, y ≠ x → score y w < score x w

/-- Every value of B is bounded by some value of A on the same word. -/
def Bounds (A B : Finset (Profile D)) :=
  ∀ w : Word D, ∀ x ∈ B, ∃ y ∈ A, score x w ≤ score y w

/-- All matching lists agree in all directions. Both orders of each
pair of lists occur in the universal quantifier. -/
def Determines (P : Finset (Word D)) (H : Word D → ℝ) (m : ℕ) :=
  ∀ A B, Small P H m A → Small P H m B → Bounds A B

def SingleFace (P : Finset (Word D)) (H : Word D → ℝ) (v : Profile D) :=
  ∃ w ∈ P, Feasible P H v ∧ score v w = H w ∧
    ∀ x, Feasible P H x → score x w = H w → x = v

/-- A single numerical envelope attained by every matching list. -/
def Envelope (B : Finset (Profile D)) (G : Word D → ℝ) :=
  ∀ w, (∀ x ∈ B, score x w ≤ G w) ∧ ∃ x ∈ B, score x w = G w

theorem prefix_words (N : ℕ) (w : Word D) :
    w ∈ budget D N ↔ 0 < ∑ i, w i ∧ (∑ i, w i) ≤ N := by
  sorry

theorem prefix_axes {N : ℕ} (pos : 0 < N) : Axes (budget D N) := by
  sorry

theorem vertex_unique (vx : Vertex P H x) (hits : active P H x ⊆ active P H y) : x = y := by
  sorry

theorem finite_vertices (P : Finset (Word D)) (H : Word D → ℝ) :
    ∃ V : Finset (Profile D), Vertices P H V := by
  sorry

theorem vertex_test (P : Finset (Word D)) (H : Word D → ℝ) (x : Profile D) :
    Vertex P H x ↔ Feasible P H x ∧ ∃ S ∈ P.powerset,
      (∀ w ∈ S, score x w = H w) ∧
      ∀ y, (∀ w ∈ S, score y w = H w) → y = x := by
  sorry

theorem vertex_bound (vv : Vertices P H V) : V.card ≤ 2 ^ P.card := by
  sorry

theorem vertex_extension {x : Profile D} (axes : Axes P) (hx : Feasible P H x) (w : Word D) :
    ∃ v, Vertex P H v ∧ active P H x ⊆ active P H v ∧ score x w ≤ score v w := by
  sorry

theorem exposes (vx : Vertex P H x) (hy : Feasible P H y) (ne : y ≠ x) :
    score y (expose P H x) < score x (expose P H x) := by
  sorry

theorem pool_safe (vv : Vertices P H V) {v : Profile D} (hv : v ∈ V)
    (mem : x ∈ pool V v) : Feasible P H x ∧ x ≠ v := by
  sorry

theorem avoid_vertex (axes : Axes P) (vv : Vertices P H V) {v : Profile D} (hv : v ∈ V)
    (hx : Feasible P H x) (ne : x ≠ v) :
    ∃ y ∈ pool V v, active P H x ⊆ active P H y := by
  sorry

theorem realization (axes : Axes P) (vv : Vertices P H V) (m : ℕ) :
    (∃ B, Small P H m B) ↔ Test P H m V := by
  sorry

theorem avoids (axes : Axes P) (vv : Vertices P H V) (hv : x ∈ V) (m : ℕ) :
    (∃ B, Small P H m B ∧ x ∉ B) ↔ Test P H m (pool V x) := by
  sorry

theorem forced_iff (axes : Axes P) (vv : Vertices P H V) (existsB : ∃ B, Small P H m B)
    (x : Profile D) : Forced P H m x ↔ x ∈ Z P H m V := by
  sorry

theorem forced_basis (axes : Axes P) (vv : Vertices P H V) (existsB : ∃ B, Small P H m B)
    (x : Profile D) : (∀ B, Small P H m B → x ∈ basis B) ↔ x ∈ Z P H m V := by
  sorry

theorem determines_iff (axes : Axes P) (vv : Vertices P H V)
    (existsB : ∃ B, Small P H m B) :
    Determines P H m ↔ (Z P H m V).card = m ∨ Z P H m V = V := by
  sorry

theorem decode (axes : Axes P) (vv : Vertices P H V) (h : Small P H m B)
    (stop : (Z P H m V).card = m ∨ Z P H m V = V) :
    basis B = Z P H m V ∧ Bounds (Z P H m V) B ∧ Bounds B (Z P H m V) := by
  sorry

theorem common_envelope [Nonempty D] (axes : Axes P) (existsB : ∃ B, Small P H m B) :
    Determines P H m ↔ ∃ G, ∀ B, Small P H m B → Envelope B G := by
  sorry

theorem unrestricted (existsB : ∃ B, Matches P H B) (v : Profile D) :
    (∀ B, Matches P H B → v ∈ B) ↔ SingleFace P H v := by
  sorry

theorem unrestricted_pool (axes : Axes P) (vv : Vertices P H V)
    (existsB : ∃ B, Matches P H B) {v : Profile D} (hv : v ∈ V) :
    SingleFace P H v ↔ ¬ Hits P H (pool V v) := by
  sorry

theorem decoder (D : Type) [Fintype D] (N : ℕ) (pos : 0 < N) (H : Word D → ℝ) :
    ∃ V : Finset (Profile D), Vertices (budget D N) H V ∧
      ∀ m : ℕ, ((∃ B, Small (budget D N) H m B) ↔ Test (budget D N) H m V) ∧
      (Test (budget D N) H m V →
        (∀ x, Forced (budget D N) H m x ↔ x ∈ Z (budget D N) H m V) ∧
        (Determines (budget D N) H m ↔
          (Z (budget D N) H m V).card = m ∨ Z (budget D N) H m V = V) ∧
        (Determines (budget D N) H m → ∀ B, Small (budget D N) H m B →
          basis B = Z (budget D N) H m V ∧ Bounds (Z (budget D N) H m V) B ∧
          Bounds B (Z (budget D N) H m V))) := by
  sorry

end Graviterra.Decoder

module
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fintype.Option

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ}

def cost (c : J → ℕ) := ∑ j, c j

def Word (J : Type*) [Fintype J] (N : ℕ) :=
  { c : J → ℕ // 0 < cost c ∧ cost c ≤ N }

def total (v : J → ℝ) (c : J → ℕ) : ℝ := ∑ j, (c j : ℝ) * v j

end Replication.FiniteBudget
end

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- A gain row is the root score minus a rival's score. -/
def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

end Graviterra.Uniform
end

/-!
# Graviterra · Finite natural scores and permanent domination
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Scores
open Finset Replication.FiniteBudget Graviterra.Uniform
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- Total score of an integer count word under a natural row. -/
def score (v x : D → ℕ) := ∑ j, x j * v j

/-!
# Graviterra · Strict priorities and closure of an observation
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

def closedBy (s : I → D → ℕ) (m : ℕ) (A : Set I) : Set I :=
  {i | ∀ x : Word D m, ∃ j ∈ A, score (s i) x.val ≤ score (s j) x.val}

def anti (s : I → D → ℕ) (m : ℕ) : Prop :=
  ∀ A i j, i ∉ closedBy s m A → j ∉ closedBy s m A →
    i ∈ closedBy s m (insert j A) → j ∈ closedBy s m (insert i A) → i = j

end Graviterra.Scores
end

namespace Graviterra.Saturation

variable {V : Type*}

structure IsClosure (C : Set V → Set V) : Prop where
  ext : ∀ A, A ⊆ C A
  mono : ∀ {A B}, A ⊆ B → C A ⊆ C B
  idem : ∀ A, C (C A) ⊆ C A

def Anti (C : Set V → Set V) : Prop :=
  ∀ (A : Set V) (x y : V), x ∉ C A → y ∉ C A →
    x ∈ C (insert y A) → y ∈ C (insert x A) → x = y

def Below (D C : Set V → Set V) : Prop := ∀ A, D A ⊆ C A

structure Piece (C D : Set V → Set V) : Prop where
  closed : IsClosure D
  anti : Anti D
  below : Below D C

def roots (C : Set V → Set V) : Set V := {x | x ∈ C {z | z ≠ x}}

def trim (C : Set V → Set V) (B A : Set V) : Set V := A ∪ (B ∩ C A)

def cut (x y : V) : Set V := {z | z ≠ x ∧ z ≠ y}

def K (C : Set V → Set V) (x y : V) : Prop :=
  x ≠ y ∧ x ∈ roots C ∧ y ∈ roots C ∧ x ∉ C (cut x y) ∧ y ∉ C (cut x y)

def H (C : Set V → Set V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ A, x ∉ C A ∧ y ∉ C A ∧ x ∈ C (insert y A) ∧ y ∈ C (insert x A)

def Independent (E : V → V → Prop) (B : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ B → y ∈ B → ¬ E x y

variable {C D E : Set V → Set V} {A B F : Set V} {x y : V}

theorem saturation_iff (h : IsClosure C) :
    (K C = H C) ↔ ∀ D, Piece C D → Piece C (trim C (roots D)) := by
  sorry

structure MaxIndependent (C : Set V → Set V) (B : Set V) : Prop where
  active : B ⊆ roots C
  free : Independent (K C) B
  maximal : ∀ F, F ⊆ roots C → Independent (K C) F → B ⊆ F → F ⊆ B

structure MaxPiece (C D : Set V → Set V) : Prop where
  piece : Piece C D
  maximal : ∀ E, Piece C E → Below D E → Below E D

theorem maximal_classification (h : IsClosure C) (eq : K C = H C) :
    MaxPiece C D ↔ ∃! B, MaxIndependent C B ∧ D = trim C B := by
  sorry

variable {ι : Type*}

def Represents (C : Set V → Set V) (family : ι → Set V → Set V) : Prop :=
  (∀ i, Piece C (family i)) ∧ (∀ A x, x ∈ C A ↔ ∃ i, x ∈ family i A)

def Proper (G : V → V → Prop) (f : V → ι) : Prop :=
  ∀ ⦃x y⦄, G x y → f x ≠ f y

theorem cover_iff_coloring [Nonempty ι] (h : IsClosure C) (eq : K C = H C) :
    (∃ family : ι → Set V → Set V, Represents C family) ↔
    ∃ f : V → ι, Proper (K C) f := by
  sorry

def neighborhood (G : V → V → Prop) (A : Set V) : Set V :=
  {x | x ∈ A ∨ ∀ y, G x y → y ∈ A}

variable {G : V → V → Prop}

theorem neighborhood_K (sym : ∀ ⦃x y⦄, G x y → G y x) (irr : ∀ x, ¬ G x x) :
    K (neighborhood G) = G := by
  sorry

theorem neighborhood_cover_iff [Nonempty ι] (sym : ∀ ⦃x y⦄, G x y → G y x)
    (irr : ∀ x, ¬ G x x) :
    (∃ family : ι → Set V → Set V, Represents (neighborhood G) family) ↔
    ∃ f : V → ι, Proper G f := by
  sorry

end Graviterra.Saturation

namespace Graviterra.Filtration

variable {V : Type*} {C : ℕ → Set V → Set V} {T r : ℕ}

def Active (F : Set V → Set V) (i : V) : Prop :=
  i ∈ F {x | x ≠ i}

def Adj (C : ℕ → Set V → Set V) (T : ℕ) (i j : V) : Prop :=
  i ≠ j ∧ ∃ n, 1 ≤ n ∧ n ≤ T ∧ Active (C n) i ∧ Active (C n) j ∧
    i ∉ C n {x | x ≠ i ∧ x ≠ j} ∧ j ∉ C n {x | x ≠ i ∧ x ≠ j}

def Coloring (C : ℕ → Set V → Set V) (T r : ℕ) : Prop :=
  ∃ c : V → Fin r, ∀ i j, Adj C T i j → c i ≠ c j

def Decreasing (C : ℕ → Set V → Set V) (T : ℕ) : Prop :=
  ∀ m n, 1 ≤ m → m ≤ n → n ≤ T → ∀ A, C n A ⊆ C m A

def Anti (F : Set V → Set V) : Prop :=
  ∀ A i j, i ∉ F A → j ∉ F A → i ∈ F (insert j A) → j ∈ F (insert i A) → i = j

def LeastPremises (F : Set V → Set V) : Prop :=
  ∀ i, Active F i → ∃ S, i ∉ S ∧ i ∈ F S ∧ ∀ A, i ∉ A → i ∈ F A → S ⊆ A

def Closed (F : Set V → Set V) : Prop :=
  F ∅ = ∅ ∧ (∀ A, A ⊆ F A) ∧ (∀ A B, A ⊆ B → F A ⊆ F B) ∧
    (∀ A, F (F A) = F A)

def UnionAt (C : ℕ → Set V → Set V) (T : ℕ)
    (D : Fin r → ℕ → Set V → Set V) : Prop :=
  ∀ n, 1 ≤ n → n ≤ T → ∀ A i, i ∈ C n A ↔ ∃ k, i ∈ D k n A

def Representable (C : ℕ → Set V → Set V) (T r : ℕ) : Prop :=
  ∃ D : Fin r → ℕ → Set V → Set V, UnionAt C T D ∧
    (∀ k, Decreasing (D k) T) ∧
    (∀ k n, 1 ≤ n → n ≤ T → Closed (D k n) ∧ Anti (D k n))

theorem coloring_of_union (hr : 0 < r) (D : Fin r → ℕ → Set V → Set V)
    (un : UnionAt C T D) (down : ∀ k, Decreasing (D k) T)
    (anti : ∀ k n, 1 ≤ n → n ≤ T → Anti (D k n)) :
    Coloring C T r := by
  sorry

def Exchange (C : ℕ → Set V → Set V) (T : ℕ) (i j : V) : Prop :=
  i ≠ j ∧ ∃ n, 1 ≤ n ∧ n ≤ T ∧ ∃ A, i ∉ C n A ∧ j ∉ C n A ∧
    i ∈ C n (insert j A) ∧ j ∈ C n (insert i A)

theorem union_of_exchange_coloring
    (cl : ∀ n, 1 ≤ n → n ≤ T → Closed (C n)) (down : Decreasing C T)
    (c : V → Fin r) (proper : ∀ i j, Exchange C T i j → c i ≠ c j) :
    Representable C T r := by
  sorry

theorem representable_iff_coloring (hr : 0 < r)
    (cl : ∀ n, 1 ≤ n → n ≤ T → Closed (C n)) (down : Decreasing C T)
    (least : ∀ n, 1 ≤ n → n ≤ T → LeastPremises (C n)) :
    Representable C T r ↔ Coloring C T r := by
  sorry

end Graviterra.Filtration

noncomputable section

namespace Graviterra.Resolution

open Finset Replication.FiniteBudget Graviterra.Scores

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {T r n : ℕ} {s t : V → D → ℕ}

def Refines (s t : V → D → ℕ) (T : ℕ) : Prop :=
  ∀ x : Word D T, Function.Injective (fun i => score (t i) x.val) ∧
    ∀ i j, score (s i) x.val < score (s j) x.val →
      score (t i) x.val < score (t j) x.val

def Resolves (s : V → D → ℕ) (T r : ℕ) : Prop :=
  ∃ t : Fin r → V → D → ℕ, (∀ a, Refines s (t a) T) ∧
    ∀ n, 1 ≤ n → n ≤ T → ∀ A i,
      i ∈ closedBy s n A ↔ ∃ a, i ∈ closedBy (t a) n A

theorem label_bound (s : V → D → ℕ) (T : ℕ) : Resolves s T (Fintype.card V) := by
  sorry

end Graviterra.Resolution

end

noncomputable section

namespace Graviterra.Resolution

open Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {T r n : ℕ} {s : V → D → ℕ}

theorem strict_iff_coloring (hr : 0 < r)
    (least : ∀ n, 1 ≤ n → n ≤ T → LeastPremises (closedBy s n)) :
    Resolves s T r ↔ Coloring (closedBy s) T r := by
  sorry

end Graviterra.Resolution

end

noncomputable section

namespace Graviterra.Resolution

open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration

open Graviterra.Saturation (neighborhood Proper)

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {T r n : ℕ} {s : V → D → ℕ}

variable {G : V → V → Prop}

omit [Fintype V] in
theorem two_partners {i j k : V} {a b : ℕ} (ne : j ≠ k)
    (hj : Active (closedBy s a) j) (hk : Active (closedBy s b) k)
    (u : i ∉ closedBy s a {x | x ≠ i ∧ x ≠ j})
    (v : i ∉ closedBy s b {x | x ≠ i ∧ x ≠ k}) :
    ¬ Active (closedBy s (a+b)) i := by
  sorry

omit [Fintype V] in
theorem neighborhood_law (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (full : ∀ i, ∃ j, G i j) (hn : 1 ≤ n) (A : Set V) (i : V) :
    i ∈ closedBy s n A ↔ i ∈ A ∨ ((∀ j, G i j → j ∈ A) ∧
        (n = 1 ∨ ∀ j k, G i j → G i k → j = k)) := by
  sorry

end Graviterra.Resolution

end

noncomputable section

namespace Graviterra.Resolution

open Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration

open Graviterra.Saturation (neighborhood Proper)

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {T r n : ℕ} {s : V → D → ℕ}

variable {G : V → V → Prop}

theorem additive_iff_abstract [Nonempty D] (hr : 0 < r)
    (least : ∀ n, 1 ≤ n → n ≤ T → LeastPremises (closedBy s n)) :
    Resolves s T r ↔ Representable (closedBy s) T r := by
  sorry

omit [Fintype V] in
theorem neighborhood_edges (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (full : ∀ i, ∃ j, G i j) (hT : 1 ≤ T) :
    Adj (closedBy s) T = G := by
  sorry

theorem neighborhood_exact (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (full : ∀ i, ∃ j, G i j) (hT : 1 ≤ T) (hr : 0 < r) :
    Resolves s T r ↔ ∃ c : V → Fin r, Proper G c := by
  sorry

end Graviterra.Resolution

end

noncomputable section

namespace Graviterra.Resolution

open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration

open Graviterra.Saturation (neighborhood neighborhood_K)

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {s : V → D → ℕ} {G : V → V → Prop}

abbrev Edge (G : V → V → Prop) :=
  {e : Finset V // ∃ i j, G i j ∧ e = {i, j}}

def incidence (G : V → V → Prop) (i : V) (e : Edge G) : ℕ :=
  if i ∈ e.val then 1 else 0

theorem incidence_realizes (sym : ∀ ⦃i j⦄, G i j → G j i)
    (full : ∀ i, ∃ j, G i j) :
    closedBy (incidence G) 1 = neighborhood G := by
  sorry

def TopPair (s : V → D → ℕ) (e : Edge G) (d : D) : Prop :=
  ∀ i, i ∈ e.val ↔ ∀ j, s j d ≤ s i d

theorem probe_minimum (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i) :
    Fintype.card (Edge G) ≤ Fintype.card D := by
  sorry

omit [Fintype V] in
theorem incidence_iff (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i) :
    closedBy s 1 = neighborhood G ↔
      (∀ e : Edge G, ∃ d, TopPair s e d) ∧
      ∀ i d, ∃ j, G i j ∧ s i d ≤ s j d := by
  sorry

theorem minimal_top_pairs (base : closedBy s 1 = neighborhood G)
    (sym : ∀ ⦃i j⦄, G i j → G j i) (irr : ∀ i, ¬ G i i)
    (eq : Fintype.card (Edge G) = Fintype.card D) :
    ∃ f : Edge G ≃ D, ∀ e, TopPair s e (f e) := by
  sorry

end Graviterra.Resolution

end

noncomputable section

namespace Graviterra.Resolution

open Graviterra.Scores Graviterra.Filtration

open Graviterra.Saturation (neighborhood K Proper cut)

open scoped Classical

variable {V : Type} {F : Set V → Set V}

def Principal (F : Set V → Set V) : Prop :=
  (∀ i, Active F i) ∧ LeastPremises F

theorem pair_graph (cl : Closed F) (pr : Principal F) :
    F = neighborhood (K F) ∧ (∀ ⦃i j⦄, K F i j → K F j i) ∧
    (∀ i, ¬ K F i i) ∧ ∀ i, ∃ j, K F i j := by
  sorry

variable {D E : Type} [Fintype D] [Fintype E] [Nonempty D] [Nonempty E]
  {s : V → D → ℕ} {t : V → E → ℕ} {T r : ℕ}

theorem pair_reconstruction (ps : Principal (closedBy s 1)) (pt : Principal (closedBy t 1)) :
    K (closedBy s 1) = K (closedBy t 1) ↔
      ∀ n, 1 ≤ n → closedBy s n = closedBy t n := by
  sorry

theorem price_from_pairs [Fintype V] (ps : Principal (closedBy s 1))
    (hT : 1 ≤ T) (hr : 0 < r) :
    Resolves s T r ↔ ∃ c : V → Fin r, Proper (K (closedBy s 1)) c := by
  sorry

end Graviterra.Resolution

end

noncomputable section

namespace Graviterra.DelaySpectrum

open Graviterra.Scores Graviterra.Filtration Graviterra.Resolution

open scoped Classical

variable {V : Type} [Fintype V] {C : Set V → Set V}

abbrev Column (C : Set V → Set V) := {Z : Set V // C Z = Z}

def table (C : Set V → Set V) (i : V) (p : Column C → ℕ) (j : V) (Z : Column C) : ℕ :=
  if j ∈ Z.val then 0 else if j ∈ C (insert i Z.val) then 1 else p Z

theorem table_one (cl : Closed C) (i : V) (p : Column C → ℕ) (hp : ∀ Z, 1 ≤ p Z) :
    closedBy (table C i p) 1 = C := by
  sorry

omit [Fintype V] in
theorem unary_stable {D : Type} [Fintype D] (s : V → D → ℕ) (base : closedBy s 1 = C)
    (unary : ∀ A i, i ∈ C A → ∃ j ∈ A, i ∈ C {j}) (n : ℕ) (hn : 1 ≤ n) :
    closedBy s n = C := by
  sorry

end Graviterra.DelaySpectrum

end

namespace Graviterra.DelaySpectrum

open Graviterra.Filtration

variable {V : Type} [Fintype V] {C : Set V → Set V}

def Unary (C : Set V → Set V) : Prop :=
  ∀ A i, i ∈ C A → ∃ j ∈ A, i ∈ C {j}

def Witness (C : Set V → Set V) (i x : V) (A : Set V) : Prop :=
  i ∉ A ∧ x ∈ A ∧ i ∈ C A ∧ i ∉ C (A \ {x}) ∧ i ∉ C {x}

theorem nonunary_witness (cl : Closed C) (bad : ¬ Unary C) :
    ∃ i x : V, ∃ A : Set V, Witness C i x A := by
  sorry

theorem outside (cl : Closed C) (anti : Anti C) {A Z : Set V} {i : V}
    (out : i ∉ A) (forced : i ∈ C A) (miss : i ∉ C Z) :
    ∃ a ∈ A, a ∉ C (insert i Z) := by
  sorry

end Graviterra.DelaySpectrum

noncomputable section

namespace Graviterra.DelaySpectrum

open Graviterra.Scores Graviterra.Filtration Graviterra.Resolution

open scoped Classical

variable {V : Type} [Fintype V] {C : Set V → Set V} {i x : V} {A : Set V}

theorem forever (cl : Closed C) (ac : Anti C) (i : V) :
    ∃ s : V → Column C → ℕ, closedBy s 1 = C ∧
      ∀ n, 1 ≤ n → ∀ A, i ∈ closedBy s n A ↔ i ∈ C A := by
  sorry

theorem prescribed (cl : Closed C) (ac : Anti C) (w : Witness C i x A)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ s : V → Column C → ℕ, closedBy s 1 = C ∧
      i ∈ closedBy s k A ∧ i ∉ closedBy s (k+1) A := by
  sorry

theorem spectrum (cl : Closed C) (ac : Anti C) (bad : ¬ Unary C) :
    ∃ i : V, ∃ A : Set V, i ∉ A ∧ i ∈ C A ∧
      (∃ s : V → Column C → ℕ, closedBy s 1 = C ∧ ∀ n, 1 ≤ n → i ∈ closedBy s n A) ∧
      ∀ k, 1 ≤ k → ∃ s : V → Column C → ℕ, closedBy s 1 = C ∧
        i ∈ closedBy s k A ∧ i ∉ closedBy s (k+1) A := by
  sorry

def RigidAt (C : Set V → Set V) (n : ℕ) : Prop :=
  ∀ (D E : Type) [Fintype D] [Fintype E] (s : V → D → ℕ) (t : V → E → ℕ),
    closedBy s 1 = C → closedBy t 1 = C → closedBy s n = closedBy t n

theorem rigidity (cl : Closed C) (ac : Anti C) :
    (RigidAt C 2 ↔ Unary C) ∧ (Unary C ↔ ∀ n, 1 ≤ n → RigidAt C n) := by
  sorry

end Graviterra.DelaySpectrum

end

noncomputable section

namespace Graviterra.DelaySpectrum

open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Resolution

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]

variable {s t : V → D → ℕ} {i x : V} {A : Set V}

def SameOrders (s t : V → D → ℕ) : Prop :=
  ∀ d a b, s a d ≤ s b d ↔ t a d ≤ t b d

def StrictOrders (s : V → D → ℕ) : Prop :=
  ∀ d, Function.Injective (fun j => s j d)

theorem strict_prescribed (strict : StrictOrders s) (w : Witness (closedBy s 1) i x A)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ closedBy t 1 = closedBy s 1 ∧
      i ∈ closedBy t k A ∧ i ∉ closedBy t (k+1) A := by
  sorry

theorem strict_forever (strict : StrictOrders s) (i : V) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ closedBy t 1 = closedBy s 1 ∧
      ∀ n, 1 ≤ n → ∀ A, i ∈ closedBy t n A ↔ i ∈ closedBy s 1 A := by
  sorry

theorem strict_spectrum (strict : StrictOrders s) (w : Witness (closedBy s 1) i x A) :
    (∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      ∀ n, 1 ≤ n → i ∈ closedBy t n A) ∧
    ∀ k, 1 ≤ k → ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧
      closedBy t 1 = closedBy s 1 ∧ i ∈ closedBy t k A ∧ i ∉ closedBy t (k+1) A := by
  sorry

end Graviterra.DelaySpectrum

end

/-! Graviterra · Determination, timing and finite-horizon isolation. -/

namespace Graviterra.Rigidity

variable {V : Type}

def Covers (C : Set V → Set V) (i : V) (A : Set V) (n : ℕ) : Prop :=
  ∃ X : Fin n → Set V, (∀ p, i ∉ C (X p)) ∧ ∀ a ∈ A, ∃ p, a ∈ X p

def Compatible (C : Set V → Set V) (i : V) (A : Set V) (n : ℕ) : Prop :=
  ∃ X : Fin n → Set V, (∀ p, i ∉ C (X p)) ∧ (∀ a ∈ A, ∃ p, a ∈ X p) ∧
    ∀ p, A ⊆ C (insert i (X p))

def PairTest (C : Set V → Set V) : Prop :=
  ∀ i : V, ∀ A : Set V, Covers C i A 2 → Compatible C i A 2

def Obstructed (C : Set V → Set V) (i : V) (A : Set V) : Prop :=
  ∃ B : Set V, B ⊆ A ∧ B.Nonempty ∧ ∀ X : Set V, i ∉ C X →
    B ⊆ C (insert i X) → ∀ a ∈ B, a ∉ X

end Graviterra.Rigidity

namespace Graviterra.Rigidity

open Graviterra.Filtration

variable {V : Type} {C : Set V → Set V} {i : V} {A X Y : Set V}

theorem amplify (cl : Closed C) (h : PairTest C) (i : V) (A : Set V)
    (n : ℕ) (cov : Covers C i A n) : Compatible C i A n := by
  sorry

def Copoint (C : Set V → Set V) (i : V) (X : Set V) : Prop :=
  C X = X ∧ i ∉ X ∧ ∀ Y, X ⊆ Y → i ∉ C Y → Y ⊆ X

def CopointTest (C : Set V → Set V) : Prop :=
  ∀ i : V, ∀ X Y : Set V, Copoint C i X → Copoint C i Y → X ≠ Y →
    ∃ Z W, Copoint C i Z ∧ Copoint C i W ∧ X ∪ Y ⊆ Z ∪ W ∧
      X ∪ Y ⊆ C (insert i Z) ∧ X ∪ Y ⊆ C (insert i W)

def Coatomistic (C : Set V → Set V) : Prop :=
  ∀ X : Set V, C X = X → ∀ i, i ∉ X →
    ∃ Z : Set V, X ⊆ Z ∧ i ∉ Z ∧ C Z = Z ∧
      ∀ j, j ∉ Z → C (insert j Z) = Set.univ

theorem pair_iff_copoints [Fintype V] (cl : Closed C) :
    PairTest C ↔ CopointTest C := by
  sorry

def MaximalTest (C : Set V → Set V) (n : ℕ) : Prop :=
  ∀ i U, Maximal (fun A => Covers C i A n) U →
    ∃ X : Fin n → Set V, (∀ p, Copoint C i (X p)) ∧ U = ⋃ p, X p ∧
      ∀ p q, C (insert i (X p)) = C (insert i (X q))

theorem pair_iff_maximal [Fintype V] (cl : Closed C) :
    PairTest C ↔ MaximalTest C 2 := by
  sorry

theorem maximal_two_iff_all [Fintype V] (cl : Closed C) :
    MaximalTest C 2 ↔ ∀ n, MaximalTest C n := by
  sorry

theorem coatomistic_pair (cl : Closed C) (h : Coatomistic C) : PairTest C := by
  sorry

def four (S : Set (Fin 4)) : Set (Fin 4) :=
  {x | x ∈ S ∨ (0 ∈ S ∧ x ≠ 3) ∨ (1 ∈ S ∧ 2 ∈ S ∧ 3 ∈ S)}

theorem four_closed : Closed four := by
  sorry

theorem four_pair : PairTest four := by
  sorry

theorem four_not_coatomistic : ¬ Coatomistic four := by
  sorry

theorem pair_strictly_weaker :
    ∃ C : Set (Fin 4) → Set (Fin 4), Closed C ∧ PairTest C ∧ ¬ Coatomistic C := by
  sorry

theorem four_replacement :
    PairTest four ∧ Copoint four 0 {1,2} ∧ Copoint four 0 {1,3} ∧
    3 ∉ four (insert 0 {1,2}) ∧ 3 ∈ four (insert 0 {1,3}) := by
  sorry

end Graviterra.Rigidity

noncomputable section

namespace Graviterra.Rigidity

open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Resolution

open scoped Classical

variable {V D : Type} [Fintype D] {s : V → D → ℕ} {i : V} {A : Set V} {n : ℕ}

theorem win_iff_list : i ∉ closedBy s n A ↔
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ∃ w : Fin k → D,
      ∀ a ∈ A, (∑ j, s a (w j)) < ∑ j, s i (w j) := by
  sorry

variable {C : Set V → Set V} {k : ℕ}

theorem covers_of_win (_hn : 1 ≤ n) (h : i ∉ closedBy s n A) :
    Covers (closedBy s 1) i A n := by
  sorry

theorem win_of_compatible (hn : 1 ≤ n) (h : Compatible (closedBy s 1) i A n) :
    i ∉ closedBy s n A := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Finset Graviterra.Scores Graviterra.Filtration

open scoped Classical

variable {V D : Type} {A : Set V} {i : V} {n : ℕ}

abbrev RankingRule (V D : Type) := ∀ k : ℕ, (Fin k → D) → V → V → Prop

def onLetter (R : RankingRule V D) (d : D) : V → V → Prop := R 1 (fun _ => d)

def atBudget (R : RankingRule V D) (n : ℕ) (A : Set V) : Set V :=
  {i | ∀ k, 1 ≤ k → k ≤ n → ∀ w : Fin k → D, ∃ a ∈ A, R k w i a}

structure Pareto (R : RankingRule V D) : Prop where
  total : ∀ k, 1 ≤ k → ∀ (w : Fin k → D) a b, R k w a b ∨ R k w b a
  chain : ∀ k, 1 ≤ k → ∀ (w : Fin k → D) a b c, R k w a b → R k w b c → R k w a c
  weak : ∀ k, 1 ≤ k → ∀ (w : Fin k → D) a b,
    (∀ j, onLetter R (w j) a b) → R k w a b
  strict : ∀ k, 1 ≤ k → ∀ (w : Fin k → D) a b,
    (∀ j, onLetter R (w j) a b) → (∃ j, ¬ onLetter R (w j) b a) → ¬ R k w b a

variable {R : RankingRule V D}

theorem Pareto.closed [Nonempty D] (H : Pareto R) (hn : 1 ≤ n) :
    Closed (atBudget R n) := by
  sorry

theorem Pareto.covers (H : Pareto R) (h : i ∉ atBudget R n A) :
    Covers (atBudget R 1) i A n := by
  sorry

theorem Pareto.wins (H : Pareto R) (hn : 1 ≤ n)
    (h : Compatible (atBudget R 1) i A n) : i ∉ atBudget R n A := by
  sorry

variable {M : Type} [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M]

def sumRule (s : V → D → M) : RankingRule V D :=
  fun _ w a b => (∑ j, s a (w j)) ≤ ∑ j, s b (w j)

theorem pareto_sum (s : V → D → M) : Pareto (sumRule s) := by
  sorry

theorem sumRule_nat [Fintype D] (s : V → D → ℕ) (n : ℕ) :
    atBudget (sumRule s) n = closedBy s n := by
  sorry

theorem sumRule_cast [Fintype D] (s : V → D → ℕ) (n : ℕ) :
    atBudget (sumRule (fun i d => (s i d : ℝ))) n = closedBy s n := by
  sorry

theorem Pareto.reconstruct (H : Pareto R) (test : PairTest (atBudget R 1)) (hn : 1 ≤ n) :
    i ∉ atBudget R n A ↔ Covers (atBudget R 1) i A n := by
  sorry

theorem Pareto.rigidity {E : Type} {S : RankingRule V E}
    (H : Pareto R) (G : Pareto S) (test : PairTest (atBudget R 1))
    (eq : atBudget R 1 = atBudget S 1) (m : ℕ) : atBudget R m = atBudget S m := by
  sorry

theorem real_rigidity {E : Type} (s : V → D → ℝ) (t : V → E → ℝ)
    (test : PairTest (atBudget (sumRule s) 1))
    (eq : atBudget (sumRule s) 1 = atBudget (sumRule t) 1) (m : ℕ) :
    atBudget (sumRule s) m = atBudget (sumRule t) m := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Finset Graviterra.Filtration Graviterra.Scores Graviterra.DelaySpectrum

open scoped Classical

variable {V : Type} {C : Set V → Set V} {A : Set V} {i : V} {n T : ℕ}

def binary (C : Set V → Set V) (a : V) (Z : Column C) : ℕ :=
  if a ∈ Z.val then 0 else 1

theorem letters_one (cl : Closed C) (i : V) (p : Column C → ℕ) (hp : ∀ Z, 1 ≤ p Z) :
    atBudget (sumRule (table C i p)) 1 = C := by
  sorry

theorem natural_binary_lower (cl : Closed C) (hn : 1 ≤ n)
    (cov : Covers C i A n) : i ∉ atBudget (sumRule (binary C)) n A := by
  sorry

theorem natural_heavy_upper (cl : Closed C) (ht : n ≤ T)
    (win : i ∉ atBudget (sumRule (table C i (fun _ => T+1))) n A) :
    Compatible C i A n := by
  sorry

def ParetoRigid (C : Set V → Set V) (n : ℕ) : Prop :=
  ∀ (D E : Type) (R : RankingRule V D) (S : RankingRule V E),
    Pareto R → Pareto S → atBudget R 1 = C → atBudget S 1 = C →
      atBudget R n = atBudget S n

def RealRigid (C : Set V → Set V) (n : ℕ) : Prop :=
  ∀ (D E : Type) (s : V → D → ℝ) (t : V → E → ℝ),
    atBudget (sumRule s) 1 = C → atBudget (sumRule t) 1 = C →
      atBudget (sumRule s) n = atBudget (sumRule t) n

theorem any_horizon (cl : Closed C) (hn : 1 ≤ n) :
    (RealRigid C n ↔ ∀ i A, Covers C i A n → Compatible C i A n) ∧
    (RealRigid C n ↔ ParetoRigid C n) := by
  sorry

theorem universal_pair (cl : Closed C) :
    (RealRigid C 2 ↔ PairTest C) ∧ (PairTest C ↔ ∀ n, 1 ≤ n → ParetoRigid C n) := by
  sorry

variable [Fintype V]

theorem binary_one (cl : Closed C) : closedBy (binary C) 1 = C := by
  sorry

theorem binary_lower (cl : Closed C) (hn : 1 ≤ n)
    (cov : Covers C i A n) : i ∉ closedBy (binary C) n A := by
  sorry

theorem heavy_upper (cl : Closed C) (ht : n ≤ T)
    (win : i ∉ closedBy (table C i (fun _ => T+1)) n A) :
    Compatible C i A n := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Finset Graviterra.Filtration Graviterra.DelaySpectrum

open scoped Classical

variable {V : Type} {C : Set V → Set V} {i : V} {A : Set V} {n : ℕ}

def lexScores (C : Set V → Set V) (T : Set V) (a : V) (Z : Column C) : ℕ ×ₗ ℕ :=
  toLex (if a ∈ C (T ∪ Z.val) then 0 else 1, if a ∈ Z.val then 0 else 1)

theorem lex_one (cl : Closed C) (T : Set V) :
    atBudget (sumRule (lexScores C T)) 1 = C := by
  sorry

theorem lex_lower (cl : Closed C) (hn : 1 ≤ n) :
    i ∉ atBudget (sumRule (lexScores C Set.univ)) n A ↔ Covers C i A n := by
  sorry

theorem lex_upper (cl : Closed C) (hn : 1 ≤ n) :
    i ∉ atBudget (sumRule (lexScores C {i})) n A ↔ Compatible C i A n := by
  sorry

theorem pair_iff_lex (cl : Closed C) :
    PairTest C ↔ ∀ i : V, ∀ A : Set V,
      i ∈ atBudget (sumRule (lexScores C Set.univ)) 2 A ↔
        i ∈ atBudget (sumRule (lexScores C {i})) 2 A := by
  sorry

theorem pair_iff_pareto (cl : Closed C) :
    PairTest C ↔ ∀ {D E : Type} (R : RankingRule V D) (S : RankingRule V E),
      Pareto R → Pareto S → atBudget R 1 = C → atBudget S 1 = C →
      ∀ n, atBudget R n = atBudget S n := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Resolution

open Graviterra.DelaySpectrum

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]

variable {s u : V → D → ℕ} {i a : V} {A : Set V}

theorem winning_ray (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (x : D → ℕ) (supp : ∀ d, d ∈ S ↔ x d ≠ 0)
    (pos : 0 < cost x) (B : ℕ) (hb : cost x ≤ B) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      ∀ w : Word D B, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∀ d, cost x * w.val d = cost w.val * x d := by
  sorry

theorem primitive_delay (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (x : D → ℕ) (supp : ∀ d, d ∈ S ↔ x d ≠ 0)
    (pos : 0 < cost x) (B : ℕ) (hb : cost x ≤ B) (prim : univ.gcd x = 1) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      i ∈ closedBy t (cost x - 1) A ∧ i ∉ closedBy t (cost x) A ∧
      ∀ w : Word D B, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∃ k : ℕ, 0 < k ∧ ∀ d, w.val d = k * x d := by
  sorry

theorem private_delay (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D) (Y : D) (hy : Y ∈ S) (hr : 2 ≤ S.card)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (N : ℕ) (hN : S.card ≤ N) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      i ∈ closedBy t (N-1) A ∧ i ∉ closedBy t N A := by
  sorry

theorem delay_of_cover [Nonempty D] (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (N : ℕ) (cov : Covers (closedBy s 1) i A N) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      i ∈ closedBy t (N-1) A ∧ i ∉ closedBy t N A := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Graviterra.Filtration Graviterra.Scores Graviterra.DelaySpectrum

open scoped Classical

variable {V : Type} [Fintype V] {C : Set V → Set V} {A : Set V} {i : V} {n : ℕ}

theorem possible (cl : Closed C) (hn : 1 ≤ n) :
    Covers C i A n ↔ ∃ (D : Type) (_ : Fintype D) (s : V → D → ℕ),
      closedBy s 1 = C ∧ i ∉ closedBy s n A := by
  sorry

theorem necessary (cl : Closed C) (hn : 1 ≤ n) :
    Compatible C i A n ↔ ∀ (D : Type) [Fintype D] (s : V → D → ℕ),
      closedBy s 1 = C → i ∉ closedBy s n A := by
  sorry

theorem rigidity_at (cl : Closed C) (hn : 1 ≤ n) :
    RigidAt C n ↔ ∀ i A, Covers C i A n → Compatible C i A n := by
  sorry

theorem two_copies (cl : Closed C) :
    (RigidAt C 2 ↔ PairTest C) ∧ (PairTest C ↔ ∀ n, 1 ≤ n → RigidAt C n) := by
  sorry

variable {D : Type} [Fintype D] [Nonempty D] {s : V → D → ℕ}

theorem fixed_order_spectrum (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) :
    (∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      ∀ k, 1 ≤ k → i ∈ closedBy t k A) ∧
    ∀ N, 1 ≤ N → (Covers (closedBy s 1) i A N ↔
      ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
        i ∈ closedBy t (N-1) A ∧ i ∉ closedBy t N A) := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Finset Replication.FiniteBudget Graviterra.Resolution

open Graviterra.Filtration Graviterra.Scores Graviterra.DelaySpectrum

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] {C : Set V → Set V}

variable {A B X : Set V} {i : V} {s : V → D → ℕ}

theorem obstruction_of_hidden (cl : Closed C) (base : closedBy s 1 = C)
    (hide : ∀ n, i ∈ closedBy s n A) : Obstructed C i A := by
  sorry

theorem obstruction_table (cl : Closed C) (o : Obstructed C i A) (n : ℕ) :
    i ∈ closedBy (table C i (fun _ => Fintype.card V + 1)) n A := by
  sorry

theorem permanent_iff (cl : Closed C) :
    Obstructed C i A ↔ ∃ (E : Type) (_ : Fintype E) (t : V → E → ℕ),
      closedBy t 1 = C ∧ ∀ n, i ∈ closedBy t n A := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Filtration

def lateScores (N : ℕ) (a : Fin 3) (d : Bool) : ℕ :=
  if d then if a = 0 then N else if a = 1 then 1 else 0
  else if a = 0 then 0 else 1

def lateBase (A : Set (Fin 3)) : Set (Fin 3) :=
  {a | (a = 0 ∧ 0 ∈ A) ∨ (a = 1 ∧ (1 ∈ A ∨ (0 ∈ A ∧ 2 ∈ A))) ∨
    (a = 2 ∧ (1 ∈ A ∨ 2 ∈ A))}

theorem late_one {N : ℕ} (hN : 2 ≤ N) : closedBy (lateScores N) 1 = lateBase := by
  sorry

theorem late_closed : Closed lateBase := by
  sorry

theorem late_unobstructed : ¬ Obstructed lateBase 1 {0,2} := by
  sorry

theorem late_incompatible (n : ℕ) : ¬ Compatible lateBase 1 {0,2} n := by
  sorry

theorem lateRelease :
    ∃ (C : Set (Fin 3) → Set (Fin 3)) (i : Fin 3) (A : Set (Fin 3)),
      Closed C ∧ Covers C i A 2 ∧ ¬ Obstructed C i A ∧ ∀ n, ¬ Compatible C i A n := by
  sorry

theorem late_exact (N n : ℕ) : 1 ∉ closedBy (lateScores N) n {0,2} ↔ N+1 ≤ n := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Finset Replication.FiniteBudget Graviterra.Scores Graviterra.Resolution

open Graviterra.DelaySpectrum

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]

variable {s t : V → D → ℕ} {i : V} {A : Set V} {T : ℕ}

theorem target_refinement (strict : StrictOrders s) (i : V) (T : ℕ) (pos : 1 ≤ T) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      Refines s t T ∧ (∀ m ≤ T, anti t m) ∧
      (∀ w : Word D T, ∀ a, score (t a) w.val < score (t i) w.val ↔
        score (s a) w.val < score (s i) w.val) ∧
      ∀ m ≤ T, ∀ A, i ∈ closedBy t m A ↔ i ∈ closedBy s m A := by
  sorry

theorem strict_winning_ray (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (x : D → ℕ) (supp : ∀ d, d ∈ S ↔ x d ≠ 0)
    (pos : 0 < cost x) (B : ℕ) (hb : cost x ≤ B) (L : ℕ) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      (∀ w : Word D L, Function.Injective (fun a => score (t a) w.val)) ∧
      ∀ w : Word D B, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∀ d, cost x * w.val d = cost w.val * x d := by
  sorry

theorem strict_primitive_delay (strict : StrictOrders s) (out : i ∉ A)
    (hit : i ∈ closedBy s 1 A) (S : Finset D)
    (cover : ∀ a ∈ A, ∃ d ∈ S, s a d < s i d)
    (priv : ∀ d ∈ S, ∃ a ∈ A, ∀ e ∈ S, e ≠ d → s i e < s a e)
    (x : D → ℕ) (supp : ∀ d, d ∈ S ↔ x d ≠ 0)
    (pos : 0 < cost x) (B : ℕ) (hb : cost x ≤ B) (prim : univ.gcd x = 1) (L : ℕ) :
    ∃ t : V → D → ℕ, SameOrders s t ∧ StrictOrders t ∧ closedBy t 1 = closedBy s 1 ∧
      (∀ w : Word D L, Function.Injective (fun a => score (t a) w.val)) ∧
      i ∈ closedBy t (cost x - 1) A ∧ i ∉ closedBy t (cost x) A ∧
      ∀ w : Word D B, (∀ a ∈ A, score (t a) w.val < score (t i) w.val) ↔
        ∃ k : ℕ, 0 < k ∧ ∀ d, w.val d = k * x d := by
  sorry

end Graviterra.Rigidity

end

noncomputable section

namespace Graviterra.Rigidity

open Finset Replication.FiniteBudget Graviterra.Scores

open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D]

variable {s : V → D → ℕ} {i : V} {A : Set V} {x w : D → ℕ} {d e : D}

variable {ρ k B : ℕ}

def deleteGap (s : V → D → ℕ) (i : V) (A : Set V) (d : D) : ℕ :=
  (univ.filter (fun a => a ∈ A)).sup (fun a => s i d - s a d)

def addGap (s : V → D → ℕ) (i : V) (A : Set V) (d : D) : ℕ :=
  (univ.filter (fun a => a ∈ A)).sup (fun a => s a d - s i d)

theorem deletion_escape (margin : ∀ a ∈ A, score (s a) x + ρ ≤ score (s i) x)
    (positive : 0 < ρ) (hd : 0 < x d) (he : 0 < x e) (ne : e ≠ d) :
    ∃ w : D → ℕ, cost w + 1 = (deleteGap s i A d / ρ + 1) * cost x ∧
      0 < cost w ∧ (∀ a ∈ A, score (s a) w < score (s i) w) ∧
      ¬ ∀ j, cost x * w j = cost w * x j := by
  sorry

theorem addition_escape (margin : ∀ a ∈ A, score (s a) x + ρ ≤ score (s i) x)
    (positive : 0 < ρ) (he : 0 < x e) (ne : e ≠ d) :
    ∃ w : D → ℕ, cost w = (addGap s i A d / ρ + 1) * cost x + 1 ∧
      (∀ a ∈ A, score (s a) w < score (s i) w) ∧
      ¬ ∀ j, cost x * w j = cost w * x j := by
  sorry

theorem isolation_price (margin : ∀ a ∈ A, score (s a) x + ρ ≤ score (s i) x)
    (positive : 0 < ρ) (he : 0 < x e) (ne : e ≠ d)
    (isolates : ∀ w : Word D B, (∀ a ∈ A, score (s a) w.val < score (s i) w.val) →
      ∀ j, cost x * w.val j = cost w.val * x j) :
    ((B-1) / cost x) * ρ ≤ addGap s i A d ∧
    (0 < x d → ((B+1) / cost x) * ρ ≤ deleteGap s i A d) := by
  sorry

theorem no_global_ray [Nontrivial D] (pos : 0 < cost x)
    (win : ∀ a ∈ A, score (s a) x < score (s i) x) :
    ∃ w : D → ℕ, 0 < cost w ∧ (∀ a ∈ A, score (s a) w < score (s i) w) ∧
      ¬ ∀ j, cost x * w j = cost w * x j := by
  sorry

end Graviterra.Rigidity

end

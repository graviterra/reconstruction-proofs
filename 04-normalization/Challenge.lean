module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Graviterra · Smooth tops in the original lattice

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The inputs are original counts, a geometric configuration, and an arbitrary signed lattice basis of exposed edges. The ordered frames are derived.
-/

@[expose] public section
noncomputable section
namespace Replication.FiniteBudget
variable {I J : Type*} [Fintype J]
def cost (c : J → ℕ) := ∑ j, c j
def oddSet (c : J → ℕ) : Finset J := Finset.univ.filter fun j => c j % 2 = 1
end Replication.FiniteBudget

namespace Replication.Descent
variable {J K I : Type*} [Fintype J]
def value (c x : J → ℤ) : ℤ := ∑ j, c j * x j
def Covers (D : Set (J → ℤ)) : Prop :=
  ∀ x : J → ℤ, ∃ p ∈ D, ∀ j, x j % 2 = p j % 2
def Strict (g : I → J → ℤ) (x : J → ℤ) : Prop := ∀ i, 0 < value (g i) x
end Replication.Descent

namespace Replication.Fourteen
abbrev P := Fin 4 → ℤ
def row (a b c d : ℤ) : P := ![a,b,c,d]
def axis (j : Fin 4) : P := fun k => if k = j then 1 else 0
def ones : P := row 1 1 1 1
def len (x : P) := Replication.Descent.value ones x
end Replication.Fourteen

namespace Graviterra.Criterion
open Finset Replication.FiniteBudget
variable {I J : Type} [Fintype J]
def D (w : I → J → ℕ) (q : J → ℕ) : Set (J → ℕ) := {x | x = 0 ∨ x = q ∨ ∃ i, x = w i}
def counts (x : J → ℕ) : J → ℝ := fun j => x j
def ray (x : J → ℕ) : J → ℝ := (cost x : ℝ)⁻¹ • counts x
def others (w : I → J → ℕ) (q : J → ℕ) (i : I) : Set (J → ℝ) :=
  insert (ray q) ((fun k => ray (w k)) '' {j | i ≠ j})

def Geometric (N : ℕ) (w : I → J → ℕ) (q : J → ℕ) :=
  (∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) ∧ N < cost q ∧
  (∀ p : Finset J, ∃ x ∈ D w q, oddSet x = p) ∧
  (∀ x, counts x ∈ convexHull ℝ (counts '' D w q) → x ∈ D w q) ∧
  (∀ i, ray (w i) ∉ convexHull ℝ (others w q i))


end Graviterra.Criterion
namespace Graviterra.Smooth
open Finset
structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def wt (x : Q) := x.a+x.b+x.c+x.d
def plus (x y : Q) : Q := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def times (n : ℕ) (x : Q) : Q := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def divisor (x : Q) := (x.a.gcd x.b).gcd (x.c.gcd x.d)
def zero : Q := ⟨0,0,0,0⟩
def code (x : Q) := x.a%2 + 2*(x.b%2) + 4*(x.c%2) + 8*(x.d%2)
def Below (x y : Q) := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d
def Pos (x : Q) := 0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d
def anchors (q : Q) : List Q :=
  [⟨q.a-1,q.b,q.c,q.d⟩, ⟨q.a,q.b-1,q.c,q.d⟩,
   ⟨q.a,q.b,q.c-1,q.d⟩, ⟨q.a,q.b,q.c,q.d-1⟩]
def cost (w x : Q) := w.a*x.a + w.b*x.b + w.c*x.c + w.d*x.d
def Linear (f : Q → ℝ) := ∀ x y, f (plus x y) = f x + f y
def Inside (D : Finset Q) (x : Q) := ∀ f : Q → ℝ, Linear f →
  ∀ b, (∀ y ∈ D, b ≤ f y) → b ≤ f x

/-- In the lattice basis given by the negatives of the four primitive edge
directions, the four anchors occur and every point is below the top. -/
structure Frame (N : ℕ) (w q : Q) (U : Finset Q) : Prop where
  ordered : q.a ≤ q.b ∧ q.b ≤ q.c ∧ q.c ≤ q.d
  positive : Pos q
  prices : Pos w
  top : N < cost w q
  light : ∀ x ∈ U, 0 < cost w x ∧ cost w x ≤ N
  size : U.card = 14
  box : ∀ x ∈ U, Below x q
  axes : ∀ x ∈ anchors q, x ∈ U
  parity : ∀ i < 16, ∃ x ∈ insert zero (insert q U), code x = i
  empty : ∀ x, Inside (insert zero (insert q U)) x → x ∈ insert zero (insert q U)
  exposed : ∃ g : Q → Q → ℝ, ∀ v ∈ U, Linear (g v) ∧ g v v = 0 ∧
    0 < g v q ∧ ∀ u ∈ U, u ≠ v → 0 < g v u


def top : Q := ⟨3,7,9,11⟩
def row0 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,6,8,9⟩,
   ⟨3,7,9,10⟩,
   ⟨2,7,9,10⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]
def row1 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,6,8,9⟩,
   ⟨3,7,9,10⟩,
   ⟨2,5,7,8⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]
def row2 : List Q :=
  [⟨2,7,9,11⟩,
   ⟨3,6,9,11⟩,
   ⟨2,6,7,9⟩,
   ⟨3,7,8,11⟩,
   ⟨2,5,6,7⟩,
   ⟨3,6,8,9⟩,
   ⟨2,4,6,7⟩,
   ⟨3,7,9,10⟩,
   ⟨2,5,7,8⟩,
   ⟨1,4,5,6⟩,
   ⟨2,4,5,6⟩,
   ⟨3,7,8,10⟩,
   ⟨2,5,6,8⟩,
   ⟨3,6,8,10⟩]


def table (k : Fin 3) := if k.val = 0 then row0.toFinset else if k.val = 1 then row1.toFinset else row2.toFinset
def unit : Q := ⟨1,1,1,1⟩
end Graviterra.Smooth
end


@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Replication.FiniteBudget
open Replication.Fourteen (P axis row)
open scoped Classical

abbrev Counts := Fin 4 → ℕ
abbrev Family := Fin 14 → Counts
def embed (x : Counts) : P := fun i => x i

/-- Signed edge coordinates. The top supports every coordinate and
every coordinate ray actually occurs. The adjacent points could a priori
be the origin or at any positive lattice distance. -/
structure EdgeBasis (w : Family) (q : Counts) (E : P ≃+ P) : Prop where
  upper : ∀ x ∈ D w q, ∀ j, E (embed x) j ≤ E (embed q) j
  directions : ∀ i, ∃ x ∈ D w q, E (embed x) i < E (embed q) i ∧
    ∀ j, j ≠ i → E (embed x) j = E (embed q) j

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}
theorem pair_floor (h : Geometric N w q) (e : EdgeBasis w q E)
    (i k : Fin 14) (ne : i ≠ k) (j : Fin 4) :
    E (embed q) j ≤ E (embed (w i)) j + E (embed (w k)) j := by
  sorry

theorem positive_contacts (h : Geometric N w q) (e : EdgeBasis w q E)
    (r : Fin 14) (i : Fin 4) : 0 < E (embed (w r)) i := by
  sorry

theorem primitive_anchors (h : Geometric N w q) (e : EdgeBasis w q E) (i : Fin 4) :
    ∃ r, E (embed (w r)) = E (embed q) - axis i := by
  sorry

end Graviterra.Normal
end

@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Graviterra.Smooth
open Replication.Fourteen (P axis row)
open scoped Classical

def asQ (x : P) : Q := ⟨(x 0).toNat,(x 1).toNat,(x 2).toNat,(x 3).toNat⟩
def lattice (z : Q) : P := row z.a z.b z.c z.d
def point (E : P ≃+ P) (x : Counts) : Q := asQ (E (embed x))
def contacts (E : P ≃+ P) (w : Family) : Finset Q := univ.image (fun i => point E (w i))
def amount : P →+ ℤ where
  toFun z := ∑ j, z j
  map_zero' := by simp
  map_add' := by intros; simp [sum_add_distrib]
def charges (E : P ≃+ P) : P := fun i => amount (E.symm (axis i))

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}
theorem normalize (h : Geometric N w q) (e : EdgeBasis w q E) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ B : P ≃+ P, (∀ z i, B z i = E z (σ i)) ∧
      Frame N (asQ (charges B)) (point B q) (contacts B w) ∧
      (∀ x ∈ D w q, lattice (point B x) = B (embed x)) ∧
      (∀ x ∈ D w q, cost (asQ (charges B)) (point B x) = Replication.FiniteBudget.cost x) ∧
      (∀ i, Pos (point B (w i))) ∧
      (∀ i, 0 < charges B i) ∧
      (∀ z, (cost (asQ (charges B)) z : ℤ) = amount (B.symm (lattice z))) := by
  sorry

end Graviterra.Normal
end

@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Graviterra.Smooth
open scoped Classical
open Replication.Fourteen (P)

def TopEdge (w : Family) (q p : Counts) :=
  p ∈ D w q ∧ p ≠ q ∧ ∃ f : P →+ ℝ, f (embed p) = f (embed q) ∧
    ∀ x ∈ D w q, x ≠ p → x ≠ q → f (embed q) < f (embed x)

/-- With coordinates in a signed lattice basis, a displacement on a
negative coordinate ray may initially have any integral length. -/
def Direction (q p : Counts) (E : P ≃+ P) (i : Fin 4) :=
  E (embed p) i < E (embed q) i ∧ ∀ j, j ≠ i → E (embed p) j = E (embed q) j

/-- The exposed edges have precisely the four negative coordinate
directions. There is no condition on nonincident points. -/
structure SmoothAt (w : Family) (q : Counts) (E : P ≃+ P) : Prop where
  forward : ∀ p, TopEdge w q p → ∃ i, Direction q p E i
  backward : ∀ i, ∃ p, TopEdge w q p ∧ Direction q p E i

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}
theorem support_of_edges (h : Geometric N w q) (e : SmoothAt w q E) :
    EdgeBasis w q E := by
  sorry

theorem smooth_iff (h : Geometric N w q) : SmoothAt w q E ↔ EdgeBasis w q E := by
  sorry

end Graviterra.Normal
end

@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion Graviterra.Smooth
open Replication.Fourteen (P axis)
open scoped Classical

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}
theorem smooth_classification (h : Geometric N w q) (s : SmoothAt w q E) :
    29 ≤ N ∧ (N ≤ 29 →
      N = 29 ∧ Replication.FiniteBudget.cost q = 30 ∧
      ∃ (σ : Equiv.Perm (Fin 4)) (B : P ≃+ P),
        (∀ z i, B z i = E z (σ i)) ∧ (∀ z, amount (B z) = amount z) ∧
        B (embed q) = lattice top ∧
        (∀ x ∈ D w q, lattice (point B x) = B (embed x)) ∧
        ∃! k : Fin 3, contacts B w = table k) := by
  sorry

theorem all_rows (k : Fin 3) :
    ∃ (w : Family) (q : Counts), Geometric 29 w q ∧
      SmoothAt w q (AddEquiv.refl P) ∧ point (AddEquiv.refl P) q = top ∧
      contacts (AddEquiv.refl P) w = table k := by
  sorry

end Graviterra.Normal
end

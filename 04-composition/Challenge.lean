module

public import Mathlib.Order.Closure
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/-!
# Independent composition and least generators

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The first equivalence concerns a closure operator taking finite sets to finite
sets. The ground type may be infinite. A least generator must be contained in
every other generator of the same closed set.

For the second equivalence, take a finite ground type and require that the
empty set is closed. A finite set indexes a primitive probe. A word is a list
of such probes, with repetitions allowed. Each word scores one fixed
alternative throughout the list, multiplying the primitive scores. Its score
on the empty list is one. The same table realizes the closure using either
all words or just one-letter words. Membership in the closure means that
some member of the input family ties or beats the candidate on each test.
-/

namespace Replication

theorem antiExchange_iff_leastBases {X : Type*} [DecidableEq X]
    {c : ClosureOperator (Finset X)} :
    (∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
      x ∈ c (insert y A) → y ∈ c (insert x A) → x = y) ↔
    ∀ D, c D = D → ∃ B, c B = D ∧ ∀ A, c A = D → B ⊆ A := by
  sorry

theorem independent_iff_antiExchange {X : Type*} [DecidableEq X] [Fintype X]
    {c : ClosureOperator (Finset X)} (h0 : c ∅ = ∅) :
    let s (f : Finset X → X → ℕ) (w : List (Finset X)) (x : X) : ℝ :=
      2 ^ (w.map (fun i => f i x)).sum
    (∃ f : Finset X → X → ℕ,
      (Nonempty (List (Finset X)) ∧
        (∀ w x, 0 ≤ s f w x) ∧
        (∀ u v, ∃ w, ∀ x, s f w x = s f u x * s f v x) ∧
        (∀ x y, (∀ w, s f w x = s f w y) → x = y)) ∧
      (∀ A x, x ∈ c A ↔ ∀ w, ∃ a ∈ A, s f w x ≤ s f w a) ∧
      (∀ A x, x ∈ c A ↔ ∀ i, ∃ a ∈ A, s f [i] x ≤ s f [i] a)) ↔
    (∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
      x ∈ c (insert y A) → y ∈ c (insert x A) → x = y) := by
  sorry

end Replication
/-!
# Decoding a fixed list of alternatives from maxima
Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The observations below are equalities of real maxima. The points may
belong to any type, and the scores can be nonlinear in the points.
The pairing theorem needs additivity only on the pairs being measured.
-/

noncomputable section
namespace Graviterra.Panels
open Finset
variable {X W I J : Type*}

/-- For a nonempty panel a point is forced exactly when some observed face is contained in {a}.
For realizable data the face is nonempty, hence is the singleton {a}.
An empty observed face precludes every matching list. In this case
both universal conditions hold vacuously for every a. -/
theorem forced_iff (s : X → W → ℝ) (E : Finset W) (H : W → ℝ)
    (ne : E.Nonempty) (a : X) :
    let feasible (x : X) := ∀ w ∈ E, s x w ≤ H w
    (∀ B : Finset X, B.Nonempty → (∀ x ∈ B, feasible x) →
      (∀ w ∈ E, ∃ x ∈ B, s x w = H w) → a ∈ B) ↔
    ∃ w ∈ E, ∀ x, feasible x → s x w = H w → x = a := by
  sorry

/-- A positive combination of tight inequalities forces every equality.
Injectivity of the basic measurements turns this into a point certificate. -/
theorem positive_certificate [Fintype I] (s : X → I → ℝ) (a : X)
    (c : I → ℝ) (pos : ∀ i, 0 < c i) (sep : Function.Injective s)
    (B : Finset X) (cap : ∀ x ∈ B, ∀ i, s x i ≤ s a i)
    (attains : ∃ x ∈ B, ∑ i, c i * s x i = ∑ i, c i * s a i) :
    a ∈ B := by
  sorry

/-- A competitor of at most the true size can be decoded from the
panel and the sums of its words with the strict exposing words. -/
theorem doubled [Fintype I] [Fintype J] [Add W] (s : X → W → ℝ)
    (A : I → X) (B : J → X) (E : Set W) (p : I → W)
    (cover : ∀ i, p i ∈ E)
    (strict : ∀ i k, k ≠ i → s (A k) (p i) < s (A i) (p i))
    (sep : ∀ i x, (∀ w ∈ E, (∀ k, s (A k) w ≤ s (A i) w) →
      s x w = s (A i) w) → x = A i)
    (add : ∀ x i w, w ∈ E → s x (p i + w) = s x (p i) + s x w)
    (size : Fintype.card J ≤ Fintype.card I)
    (matchData : ∀ w, w ∈ E ∨ (∃ i, ∃ v ∈ E, p i + v = w) →
      (∀ i, ∃ j, s (A i) w ≤ s (B j) w) ∧ (∀ j, ∃ i, s (B j) w ≤ s (A i) w)) :
    ∃ e : I ≃ J, ∀ i, B (e i) = A i := by
  sorry

end Graviterra.Panels

end

open Finset

noncomputable section

namespace Graviterra.Panels

/-- A minimal set of blockers consumes a distinct parity per blocker and
an additional dimension for each independent first win. -/
theorem rank_budget {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℝ) (N : ℕ) :
    let cost (w : J → ℕ) := ∑ j, w j
    let gain (i : I) (w : J → ℕ) := ∑ j, (w j : ℝ) * v i j
    let next : Set (J → ℝ) :=
      {x | ∃ w : J → ℕ, cost w = N+1 ∧ (∀ i, 0 < gain i w) ∧
        x = fun j => (w j : ℝ)}
    (∀ w : J → ℕ, 0 < cost w → cost w ≤ N → ¬ ∀ i, 0 < gain i w) →
    (∀ i, ∃ w : J → ℕ, 0 < cost w ∧ cost w ≤ N ∧ ∀ k, k ≠ i → 0 < gain k w) →
    (Fintype.card I ≤ ∑ k ∈ range (min N (Fintype.card J)), Nat.choose (Fintype.card J) (k+1)) ∧
    (Fintype.card I + Module.finrank ℝ (Submodule.span ℝ next) ≤ 2 ^ Fintype.card J - 1) ∧
    (Nontrivial I → Fintype.card I + 1 ≤ 2 ^ Fintype.card J - 1) := by
  sorry

/-- Fourteen essential rivals with strictly positive witnesses. Uniqueness
and the no-ties conclusion hold for every signed integer vector with
coordinate sum in (0,T], hence also for nonnegative counts in that range. -/
theorem fourteen_rivals (a b c : ℕ) :
    let T : ℤ := 30 + 11 * (a : ℤ) + 7 * b + 3 * c
    let cost (x : Fin 4 → ℤ) := ∑ j, x j
    let value (r x : Fin 4 → ℤ) := ∑ j, r j * x j
    ∃ (G : Fin 14 → Fin 4 → ℤ) (W : Fin 4 → ℤ) (V : Fin 14 → Fin 4 → ℤ),
    (∀ j, 0 < W j) ∧ cost W = T ∧ (∀ i, 0 < value (G i) W) ∧
    (∀ i, (∀ j, 0 < V i j) ∧ 0 < cost (V i) ∧ cost (V i) < T ∧
      value (G i) (V i) < 0 ∧ ∀ j, j ≠ i → 0 < value (G j) (V i)) ∧
    (∀ x, 0 < cost x → cost x ≤ T →
      (∀ i, value (G i) x ≠ 0) ∧ Function.Injective (fun i => value (G i) x) ∧
      ((∀ i, 0 ≤ value (G i) x) → x = W)) := by
  sorry

end Graviterra.Panels

end

noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def high (A : I → D → ℝ) (i : I) (p : D → ℕ) :=
  ∀ k, k ≠ i → eval (A k) p < eval (A i) p
def samePanel {J : Type*} (A : I → D → ℝ) (Q : I → D → D → ℕ) (B : J → D → ℝ) :=
  ∀ i r, (∀ l, eval (B l) (Q i r) ≤ eval (A i) (Q i r)) ∧
    ∃ l, eval (B l) (Q i r) = eval (A i) (Q i r)

/-- A list of k strictly exposed rows has a determining k by d array of
positive integral words against all lists of size at most k. -/
theorem capacity [Nontrivial D] (A : I → D → ℝ)
    (ha : ∀ i, ∃ p, high A i p) :
    ∃ Q : I → D → D → ℕ, (∀ i r, high A i (Q i r) ∧ ∀ j, 0 < Q i r j) ∧
      ∀ {J : Type*} [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I → samePanel A Q B →
      ∃ e : I ≃ J, ∀ i, B (e i) = A i := by
  sorry

theorem no_ties_lower {L : Type*} [Fintype L] (A : I → D → ℝ)
    (ha : ∀ i, ∃ p, high A i p) (P : L → D → ℕ) (w : L → I)
    (h : ∀ l, high A (w l) (P l))
    (det : ∀ B : I → D → ℝ, (∀ l, (∀ i, eval (B i) (P l) ≤ eval (A (w l)) (P l)) ∧
      ∃ i, eval (B i) (P l) = eval (A (w l)) (P l)) → ∀ i, ∃ j, B i = A j) :
    Fintype.card I * Fintype.card D ≤ Fintype.card L := by
  sorry

def covers (H : (D → ℕ) → ℝ) (E : Set (D → ℕ)) (B : Finset (D → ℝ)) :=
  (∀ x ∈ B, ∀ w ∈ E, eval x w ≤ H w) ∧ (∀ w ∈ E, ∃ x ∈ B, eval x w = H w)

def strictAt (A : Finset (D → ℝ)) (a : D → ℝ) (w : D → ℕ) :=
  ∀ x ∈ A, x ≠ a → eval x w < eval a w

theorem spare_iff (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ)
    (E : Finset (D → ℕ)) (m : ℕ) (room : A.card < m)
    (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) :
    (∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B) ↔
    (∀ x, (∀ w ∈ E, eval x w ≤ H w) → ∀ v, eval x v ≤ H v) ∧
    (∀ a ∈ A, ∀ T : Finset D, T.card + A.card ≤ m+1 →
      ∃ w ∈ E, strictAt A a w ∧ ∀ j ∈ T, 0 < w j) := by
  sorry

theorem spare_root_two (E : Finset (ℕ × ℕ)) :
    ∃ a b : ℝ, (∀ w ∈ E, (w.1:ℝ)*a + w.2*b ≤ max (w.1:ℝ) (w.2 * Real.sqrt 2)) ∧
      ∃ i j : ℕ, 0 < j ∧ max (i:ℝ) (j * Real.sqrt 2) < (i:ℝ)*a + j*b := by
  sorry

theorem tangent (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ))
    (attain : ∀ w ∈ E, ∃ i, eval (A i) w = H w)
    (bound : ∀ i w, w ∈ E → eval (A i) w ≤ H w)
    (ha : ∀ i, ∃ p, high A i p)
    (det : ∀ B : I → D → ℝ, (∀ w ∈ E, (∀ i, eval (B i) w ≤ H w) ∧
      ∃ i, eval (B i) w = H w) → ∀ i, ∃ j, B i = A j)
    (i : I) (v : D → ℝ)
    (active : ∀ w ∈ E, eval (A i) w = H w → eval v w ≤ 0)
    (fixed : ∀ w ∈ E, high A i w → eval v w = 0) : v = 0 := by
  sorry

theorem needed [Nonempty D] (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ))
    (attain : ∀ w ∈ E, ∃ i, eval (A i) w = H w)
    (bound : ∀ i w, w ∈ E → eval (A i) w ≤ H w)
    (ha : ∀ i, ∃ p, high A i p)
    (det : ∀ B : I → D → ℝ, (∀ w ∈ E, (∀ i, eval (B i) w ≤ H w) ∧
      ∃ i, eval (B i) w = H w) → ∀ i, ∃ j, B i = A j)
    (i : I) : (∃ w ∈ E, high A i w) ∧
      ∀ x : D → ℝ, (∀ w ∈ E, eval (A i) w = H w → eval x w = H w) → x = A i := by
  sorry

end Graviterra.Capacity
end
/-!
# Graviterra · The sharp factor of two
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Use coordinates x,y,z,t for the count vector (x+z,y+z,z,t).
Its cost is x+y+3z+t. The common four signed rows have envelope C.
The remaining pair has envelope |x+y| or |x-y|. For a signed common
row to win strictly, the two projections must have its prescribed signs,
and C must beat the extra pair. For an extra row to win strictly, its value must
be positive and beat C. The span test is triviality of the annihilator.
-/
namespace Graviterra.Double

def legal (n x y z t : ℤ) : Prop :=
  0 ≤ x+z ∧ 0 ≤ y+z ∧ 0 ≤ z ∧ 0 ≤ t ∧ 1 ≤ x+y+3*z+t ∧ x+y+3*z+t ≤ n

def C (n b x y : ℤ) : ℤ := 2*n*(|x|+|y|)-2*b

def full (P : ℤ → ℤ → ℤ → ℤ → Prop) : Prop :=
  ∀ a b c d : ℝ, (∀ x y z t, P x y z t →
    a*x + b*y + c*z + d*t = 0) → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

/-- Before cost 2n both lists have the same maxima. A separating
word has x=y=1, z=0 and t=2n-2. No extra row wins strictly before cost n.
The extra rows tie when x=y=0, including at the fourth unit word. -/
theorem cutoff (n : ℤ) (hn : 12 ≤ n) :
    (∀ x y b : ℤ, b < 2*n →
      max (C n b x y) |x+y| = max (C n b x y) |x-y|) ∧
    (legal (2*n) 1 1 0 (2*n-2) ∧
      max (C n (2*n) 1 1) |(1:ℤ)+1| = 2 ∧ max (C n (2*n) 1 1) |(1:ℤ)-1| = 0) ∧
    (∀ x y b : ℤ, b < n → 0 < |x| + |y| →
      |x+y| ≤ C n b x y ∧ |x-y| ≤ C n b x y) := by
  sorry

/-- Every common row has strictly winning directions spanning all four coordinates
by budget n, simultaneously in both lists. -/
theorem common (n s u : ℤ) (hn : 12 ≤ n) (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) :
    let P (x y z t : ℤ) := legal n x y z t ∧ 0 < s*x ∧ 0 < u*y ∧
      |x|+|y| < C n (x+y+3*z+t) x y
    (∃ x y z t, P x y z t) ∧ full P := by
  sorry

/-- Each extra sign pair has a strict win and full tight rank by cost n.
The signs coincide in the first list and are opposite in the second. -/
theorem extra (n s u : ℤ) (hn : 12 ≤ n) (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) :
    (∃ x y z t : ℤ, legal n x y z t ∧ 0 < s*x + u*y ∧
      C n (x+y+3*z+t) x y < s*x + u*y) ∧
    full (fun x y z t => legal n x y z t ∧ 0 ≤ s*x + u*y ∧
      C n (x+y+3*z+t) x y ≤ s*x + u*y) := by
  sorry

/-- In either list the signed common winner is unique, and every
extra term lies strictly below it. -/
theorem sign_winner (n b x y s u : ℤ) (hn : 0 < n)
    (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1)
    (hx : 0 < s*x) (hy : 0 < u*y) (gap : |x|+|y| < C n b x y) :
    2*n*(s*x+u*y)-2*b = C n b x y ∧
    (∀ r t : ℤ, (r = 1 ∨ r = -1) → (t = 1 ∨ t = -1) → (r,t) ≠ (s,u) →
       2*n*(r*x+t*y)-2*b < C n b x y) ∧
    |x+y| < C n b x y ∧ |x-y| < C n b x y := by
  sorry

end Graviterra.Double

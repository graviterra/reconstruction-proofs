module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Closure
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! Graviterra · Least generators under budgeted additive tests. -/
@[expose] public section
namespace Replication
open Finset
variable {X W : Type*}
def Hidden (s : W → X → ℝ) (A : Finset X) (x : X) : Prop :=
  ∀ t, ∃ a ∈ A, s t x ≤ s t a

def Realizes (s : W → X → ℝ) (c : ClosureOperator (Finset X)) : Prop :=
  ∀ A x, x ∈ c A ↔ Hidden s A x

structure Experiment (s : W → X → ℝ) : Prop where
  available : Nonempty W
  nonneg : ∀ t x, 0 ≤ s t x
  product : ∀ t u, ∃ w, ∀ x, s w x = s t x * s u x
  distinguishes : ∀ x y, (∀ t, s t x = s t y) → x = y


end Replication
namespace Replication
open Finset
variable {X : Type*} [DecidableEq X]
def AntiExchange (c : ClosureOperator (Finset X)) : Prop :=
  ∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
    x ∈ c (insert y A) → y ∈ c (insert x A) → x = y

def extreme (c : ClosureOperator (Finset X)) (D : Finset X) : Finset X :=
  D.filter fun x => x ∉ c (D.erase x)


end Replication
namespace Replication
open Finset
universe u v

variable {X : Type u} {W : Type v} {s : W → X → ℝ}

structure AdditiveFamily (s : W → X → ℝ) : Prop where
  available : Nonempty W
  append : ∀ t u, ∃ w, ∀ x, s w x = s t x + s u x
  distinguishes : ∀ x y, (∀ t, s t x = s t y) → x = y


theorem additive_exp (a : AdditiveFamily s) :
    Experiment (fun t x => Real.exp (s t x)) ∧
      ∀ A x, Hidden (fun t x => Real.exp (s t x)) A x ↔ Hidden s A x := by
  sorry

theorem additive_missing_empty (a : AdditiveFamily s) {c : ClosureOperator (Finset X)}
    (h : Realizes s c) : c ∅ = ∅ := by
  sorry

variable [DecidableEq X]

theorem additive_antiExchange (a : AdditiveFamily s) {c : ClosureOperator (Finset X)}
    (h : Realizes s c) : AntiExchange c := by
  sorry

variable [Fintype X]

theorem additive_classification (c : ClosureOperator (Finset X)) :
    (∃ (T : Type u) (p : T → X → ℝ), AdditiveFamily p ∧ Realizes p c) ↔
      c ∅ = ∅ ∧ AntiExchange c := by
  sorry

end Replication

namespace Replication
open Finset
universe u v
variable {X : Type u} {W : Type v} {s : W → X → ℝ}
def Seen (s : W → X → ℝ) (A : Finset X) (t : W) (v : ℝ) : Prop :=
  ∃ a ∈ A, v ≤ s t a

/-- A strict winner against all other members of a reference family. -/
def Winner (s : W → X → ℝ) (A : Finset X) (x : X) : Prop :=
  x ∈ A ∧ ∃ t, ∀ a ∈ A, a ≠ x → s t a < s t x

variable [Fintype X]

noncomputable def pool (s : W → X → ℝ) (A : Finset X) : Finset X := by
  classical
  exact univ.filter (Hidden s A)

lemma mem_pool {A : Finset X} {x : X} : x ∈ pool s A ↔ Hidden s A x := by
  classical
  simp [pool]

noncomputable def hull (s : W → X → ℝ) : ClosureOperator (Finset X) :=
  ClosureOperator.mk' (pool s)
    (by
      intro A B sub x hx
      apply mem_pool.mpr
      intro t
      obtain ⟨a, ha, le⟩ := mem_pool.mp hx t
      exact ⟨a, sub ha, le⟩)
    (fun _ x hx => mem_pool.mpr fun _ => ⟨x, hx, le_rfl⟩)
    (by
      intro A x hx
      apply mem_pool.mpr
      intro t
      obtain ⟨y, hy, xy⟩ := mem_pool.mp hx t
      obtain ⟨a, ha, ya⟩ := mem_pool.mp hy t
      exact ⟨a, ha, xy.trans ya⟩)


theorem seen_iff_hull (A B : Finset X) :
    Seen s A = Seen s B ↔ hull s A = hull s B := by
  sorry

variable [DecidableEq X]

theorem winner_iff_extreme (exp : AdditiveFamily s) (A : Finset X) (x : X) :
    Winner s A x ↔ x ∈ extreme (hull s) (hull s A) := by
  sorry

theorem reconstruction (exp : AdditiveFamily s) (A B : Finset X) :
    Seen s A = Seen s B ↔ ∀ x, Winner s A x ↔ Winner s B x := by
  sorry

theorem winning_generator (exp : AdditiveFamily s) (A : Finset X) :
    Seen s (extreme (hull s) (hull s A)) = Seen s A ∧
    ∀ B, Seen s B = Seen s A → extreme (hull s) (hull s A) ⊆ B := by
  sorry

end Replication

namespace Graviterra.Opening
open Finset

def totals (a b c : ℕ) : Fin 5 → ℤ :=
  ![0, (a:ℤ) - 3*b - 3*c, -(a:ℤ) + 2*b - 3*c,
    -(a:ℤ) - 3*b + 2*c, -3*(a:ℤ) + b + c]

def Generates (N : ℕ) (S : Finset (Fin 5)) : Prop :=
  ∀ a b c : ℕ, 0 < a+b+c → a+b+c ≤ N → ∀ i, ∃ j ∈ S, totals a b c i ≤ totals a b c j

def First (N : ℕ) (S : Finset (Fin 5)) : Prop :=
  Generates N S ∧ ∀ T, Generates N T → S ⊆ T

def Strict (a b c : ℕ) (i : Fin 5) : Prop :=
  ∀ j, j ≠ i → totals a b c j < totals a b c i


theorem opening_witnesses :
    Strict 1 0 0 1 ∧ Strict 0 1 0 2 ∧ Strict 0 0 1 3 ∧ Strict 1 1 1 0 ∧
    totals 1 1 1 = ![0,-5,-2,-2,-1] ∧
    ∀ i : Fin 5, i ≠ 0 → ∃ a b c : ℕ, 0 < a+b+c ∧ a+b+c ≤ 2 ∧
      0 < totals a b c i ∧ ∀ j, j ≠ 0 → j ≠ i → totals a b c j < 0 := by
  sorry

theorem opening_hidden :
    (∀ a b c : ℕ, a+b+c = 1 → 0 < totals a b c 1 ∨ 0 < totals a b c 4) ∧
    (∀ a b c : ℕ, 0 < a+b+c → a+b+c ≤ 2 →
      ∃ i : Fin 5, i ≠ 0 ∧ 0 < totals a b c i) := by
  sorry

theorem generators :
    First 1 {1,2,3} ∧ First 2 {1,2,3,4} ∧ ∀ N : ℕ, 3 ≤ N → First N univ := by
  sorry

theorem forced_three_five (S : Set (ℝ × ℝ))
    (bounds : ∀ x ∈ S, x.1 ≤ 3 ∧ x.2 ≤ 5) (sum : ∃ x ∈ S, x.1 + x.2 = 8) :
    ((3,5) : ℝ × ℝ) ∈ S := by
  sorry

end Graviterra.Opening

/-! Graviterra · Sharp growth under a budget cutoff. -/
noncomputable section
namespace Graviterra.Layers
open Finset
open scoped Classical
variable {D X : Type*} [Fintype D]

def cost (p : D → ℕ) := ∑ i, p i
def valid (n : ℕ) (p : D → ℕ) := 0 < cost p ∧ cost p ≤ n
def score (s : X → D → ℝ) (p : D → ℕ) (x : X) := ∑ i, (p i : ℝ) * s x i

def Covers (s : X → D → ℝ) (C : Finset X) (n : ℕ) (S : Finset X) :=
  S ⊆ C ∧ ∀ p, valid n p → ∀ x ∈ C, ∃ y ∈ S, score s p x ≤ score s p y

def Least (s : X → D → ℝ) (C : Finset X) (n : ℕ) (S : Finset X) :=
  Covers s C n S ∧ ∀ T, Covers s C n T → S ⊆ T

def Wins (s : X → D → ℝ) (C : Finset X) (p : D → ℕ) (x : X) :=
  ∀ y ∈ C, y ≠ x → score s p y < score s p x

def ray (K : ℕ) (p : D → ℕ) : D → ℕ := fun i => (K / cost p) * p i

def rays (D : Type*) [Fintype D] (K n : ℕ) : Finset (D → ℕ) := by
  classical
  let v := fun x : D → Fin (n+1) => fun i => (x i).val
  exact (univ.filter fun x => valid n (v x)).image (fun x => ray K (v x))

def Common (K H : ℕ) := 0 < K ∧ ∀ m, 0 < m → m ≤ H → m ∣ K

variable {s : X → D → ℝ} {C S T : Finset X} {a b H K : ℕ} {p : D → ℕ}

theorem least_iff :
    Least s C a S ↔ Covers s C a S ∧ ∀ x ∈ S, ∃ p, valid a p ∧ Wins s C p x := by
  sorry

theorem layer_bound [DecidableEq X] (hk : Common K H) (hab : a ≤ b) (hb : b ≤ H)
    (old : Least s C a S) (new : Least s C b T) :
    S ⊆ T ∧ (T \ S).card ≤ (rays D K b \ rays D K a).card := by
  sorry

def table (K : ℕ) (x : D → ℕ) (i : D) : ℕ :=
  K^2 + 2*K*x i - ∑ j, (x j)^2

def matrix (K : ℕ) (x : D → ℕ) (i : D) : ℝ := table K x i

theorem quadratic_gap {u x : D → ℕ} (hu : cost u = K) (hx : cost x = K) :
    score (matrix K) u u - score (matrix K) u x =
      (K : ℝ) * ∑ i, ((u i:ℝ) - x i)^2 := by
  sorry

theorem all_layers_sharp (D : Type*) [Fintype D] (hk : Common K H) :
    (∀ x ∈ rays D K H, ∀ i, table K x i ≤ 2*K^2) ∧
    (∀ p : D → ℕ, valid H p → Wins (matrix K) (rays D K H) p (ray K p)) ∧
    (∀ n ≤ H, Least (matrix K) (rays D K H) n (rays D K n)) := by
  sorry

theorem select_jump (hk : Common K b) (hab : a ≤ b)
    {U : Finset (D → ℕ)} (sel : U ⊆ rays D K b \ rays D K a) :
    let C := rays D K a ∪ U
    (∀ n ≤ a, Least (matrix K) C n (rays D K n)) ∧
      Least (matrix K) C b C ∧ C \ rays D K a = U := by
  sorry

theorem jump_iff (D : Type*) [Fintype D] (hab : a ≤ b) (j : ℕ) :
    (∃ C S T : Finset (D → ℕ),
        Least (matrix (Nat.factorial b)) C a S ∧
        Least (matrix (Nat.factorial b)) C b T ∧ (T \ S).card = j) ↔
      j ≤ (rays D (Nat.factorial b) b \ rays D (Nat.factorial b) a).card := by
  sorry

def Primitive (p : D → ℕ) : Prop := ∀ m : ℕ, (∀ i, m ∣ p i) → m = 1

theorem primitive_divides (hk : Common K H) (hp : valid H p) (prim : Primitive p)
    {q : D → ℕ} (hq : valid H q) (e : ray K p = ray K q) : cost p ∣ cost q := by
  sorry

theorem first_iff (hk : Common K H) (hp : valid H p) :
    ray K p ∉ rays D K (cost p - 1) ↔ Primitive p := by
  sorry

theorem two_probe_count (hk : Common K H) (hn : 2 ≤ a) (ha : a ≤ H) :
    (rays (Fin 2) K a \ rays (Fin 2) K (a - 1)).card = Nat.totient a := by
  sorry

theorem two_probe_jump (n j : ℕ) (hn : 2 ≤ n) :
    (∃ C S T : Finset (Fin 2 → ℕ),
        Least (matrix (Nat.factorial n)) C (n-1) S ∧
        Least (matrix (Nat.factorial n)) C n T ∧ (T \ S).card = j) ↔
      j ≤ Nat.totient n := by
  sorry

def opening (x : Fin 5) : Fin 3 → ℝ :=
  ![Opening.totals 1 0 0 x,Opening.totals 0 1 0 x,Opening.totals 0 0 1 x]

theorem opening_iff (n : ℕ) (U : Finset (Fin 5)) :
    Least opening univ n U ↔ Opening.First n U := by
  sorry

end Graviterra.Layers
end

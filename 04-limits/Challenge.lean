module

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

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Option

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Prod

public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

public import Mathlib.Analysis.SpecialFunctions.Exp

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

/-!
# Graviterra · The finite premise problem and a win at the next budget
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- A gain row is the root score minus a rival's score. -/
def Premise (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, ∀ j, j ≠ i → 0 < total (g j) x.val)

/-- Each rival has a private strict win. The root wins on a word of cost exactly N+1. -/
def Exits (N : ℕ) (g : I → D → ℝ) : Prop :=
  (∀ x : Word D N, ∃ i, total (g i) x.val ≤ 0) ∧
  (∀ i, ∃ x : Word D N, total (g i) x.val < 0 ∧
    ∀ j, j ≠ i → 0 < total (g j) x.val) ∧
  ∃ q : D → ℕ, cost q = N+1 ∧ ∀ i, 0 < total (g i) q

def H (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Premise N g}

def J (d N : ℕ) : ℕ :=
  sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (g : I → D → ℝ),
    Fintype.card D = d ∧ Fintype.card I = n ∧ Exits N g}

def P (d N : ℕ) := ∑ k ∈ range (min N d), Nat.choose d (k+1)

theorem budget (g : I → D → ℝ) (p : Premise N g) :
    Fintype.card I ≤ P (Fintype.card D) N := by
  sorry

omit [Fintype I] in
theorem basic (g : I → D → ℝ) (p : Exits N g) : Premise N g := by
  sorry

theorem le_H (g : I → D → ℝ) (p : Premise N g) :
    Fintype.card I ≤ H (Fintype.card D) N := by
  sorry

theorem le_J (g : I → D → ℝ) (p : Exits N g) :
    Fintype.card I ≤ J (Fintype.card D) N := by
  sorry

theorem upper (d N : ℕ) : J d N ≤ H d N ∧ H d N ≤ P d N := by
  sorry

/-- For each old word, one inequality blocks it, preserves every
private witness except possibly its own and, if supplied, preserves
the designated future win. -/
def Cuts (v : I → Word D N) (q : D → ℕ) : Prop :=
  ∀ x : Word D N, ∃ i, ∃ f : D → ℝ, total f x.val ≤ 0 ∧
    (∀ j, j ≠ i → 0 < total f (v j).val) ∧ (cost q = N+1 → 0 < total f q)

theorem certify (v : I → Word D N) (q : D → ℕ) (cut : Cuts v q) :
    Fintype.card I ≤ H (Fintype.card D) N ∧
    (cost q = N+1 → Fintype.card I ≤ J (Fintype.card D) N) := by
  sorry

theorem early (d N : ℕ) (early : N < d) : J d N = H d N := by
  sorry

def vect (x : D → ℕ) : D → ℝ := fun i => x i

theorem separate (V : I → D → ℕ) (pos : ∀ j, 0 < cost (V j)) (i : I)
    (x : Word D N)
    (outside : ∀ a : I → ℝ, (∀ j, 0 ≤ a j) → a i = 0 →
      ∑ j, a j • vect (V j) ≠ vect x.val) :
    ∃ f : D → ℝ, total f x.val < 0 ∧ ∀ j, j ≠ i → 0 < total f (V j) := by
  sorry

/-- Every nonnegative real representation of an affordable word uses
a single ray, whose index is in A. Normalizing by total cost identifies
this with extremality and emptiness of the indicated frequencies. -/
def Thin (N : ℕ) (V : I → D → ℕ) (A : Finset I) : Prop :=
  ∀ (x : Word D N) (a : I → ℝ), (∀ j, 0 ≤ a j) →
    ∑ j, a j • vect (V j) = vect x.val →
    ∀ i, 0 < a i → i ∈ A ∧ ∀ j, 0 < a j → j = i

theorem hullBound (V : I → D → ℕ) (A : Finset I) (pos : ∀ i, 0 < cost (V i))
    (old : ∀ i ∈ A, cost (V i) ≤ N) (thin : Thin N V A) :
    A.card ≤ H (Fintype.card D) N ∧
    (∀ w, cost (V w) = N+1 → A.card ≤ J (Fintype.card D) N) := by
  sorry

theorem thin_of_premise (g : I → D → ℝ) (p : Premise N g) :
    ∃ v : I → Word D N, Thin N (fun i => (v i).val) univ := by
  sorry

theorem characterization (d N : ℕ) :
    H d N = sSup {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (v : I → Word D N),
      Fintype.card D = d ∧ Fintype.card I = n ∧ Thin N (fun i => (v i).val) univ} := by
  sorry

def B (d n : ℕ) := ∑ i ∈ range (min d n + 1), Nat.choose d i

theorem cube (d N r : ℕ) (hd : 2 ≤ d) (positive : 1 ≤ r)
    (size : 2*r-1 ≤ min d N) :
    (2^r - 1)*2^(r-1)*B (d-(2*r-1)) (N-(2*r-2)) - 2^(r-1) + 1 ≤ J d N := by
  sorry

end Graviterra.Uniform


namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {D : Type} [Fintype D] {N : ℕ} {F : Finset (Finset D)}

/-- Each affordable extension has a coordinate common to every retained
support inside it. -/
def Common (F : Finset (Finset D)) (N : ℕ) : Prop :=
  ∀ A ∈ F, ∀ S, A ⊆ S → S.card ≤ N →
    ∃ i ∈ S, ∀ C ∈ F, C ⊆ S → i ∈ C

theorem commonMixed (size : ∀ A ∈ F, N ≤ 2*A.card ∧ 0 < A.card ∧ A.card ≤ N)
    (mixed : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → N < 2*A.card ∨ N < 2*B.card)
    (hit : Common F N) : F.card ≤ H (Fintype.card D) N := by
  sorry

theorem common (size : ∀ A ∈ F, N < 2*A.card ∧ A.card ≤ N)
    (hit : Common F N) : F.card ≤ H (Fintype.card D) N := by
  sorry

theorem blocks [DecidableEq D] (L : ℕ) (small : 2*L < N) (band : ∀ A ∈ F, N-L ≤ A.card ∧ A.card ≤ N)
    (B : Finset (Finset D)) (hits : ∀ A ∈ F, ∀ b ∈ B, (b ∩ A).Nonempty)
    (single : ∀ A ∈ F, ∀ S, A ⊆ S → S.card ≤ N → ∃ b ∈ B, (b ∩ S).card = 1) :
    F.card ≤ H (Fintype.card D) N := by
  sorry

theorem top (d N : ℕ) (pos : 0 < N) (small : N < d) :
    d.choose N ≤ J d N := by
  sorry

theorem one (d : ℕ) (hd : 2 ≤ d) : J d 1 = d ∧ H d 1 = d := by
  sorry

theorem two_lower (d : ℕ) (hd : 0 < d) : d.choose 2 + 1 ≤ H d 2 := by
  sorry

theorem two (d : ℕ) (hd : 0 < d) : H d 2 = d.choose 2 + 1 := by
  sorry

theorem random_band (d N L C : ℕ) (small : 2*L < N) (large : L+C ≤ N)
    (earlyBudget : N < d) :
    (1 - (1 / 2^C + (B d L : ℝ) * Real.exp (-(((N-L:ℕ):ℝ) / 2^(L+C))))) *
      ((B d N : ℝ) - B d (N-L)) ≤ J d N := by
  sorry

theorem uniform (ε : ℝ) (pos : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ N : ℕ, 0 < N →
      0 < P d N ∧
      |(J d N : ℝ) / P d N - 1| < ε ∧
      |(H d N : ℝ) / P d N - 1| < ε := by
  sorry

theorem exponential (d N : ℕ) (hd : 2 ≤ d) (budget : d ≤ N) :
    2^d - 2^(d/2) - 2^((d+1)/2-1) + 1 ≤ J d N := by
  sorry

open Filter ProbabilityTheory Asymptotics
open scoped Real Topology

theorem transition (N : ℕ → ℕ) (s : ℝ)
    (window : Tendsto (fun n => ((N n:ℝ) - n/2) / √n) atTop (𝓝 s)) :
    Tendsto (fun n => (J n (N n) : ℝ) / 2^n) atTop (𝓝 (cdf (gaussianReal 0 1) (2*s))) ∧
    Tendsto (fun n => (H n (N n) : ℝ) / 2^n) atTop (𝓝 (cdf (gaussianReal 0 1) (2*s))) := by
  sorry

theorem below_half (N : ℕ → ℕ) (a : ℝ) (pos : ∀ᶠ d in atTop, 0 < N d)
    (rate : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 a)) (lower : 0 ≤ a) (upper : a < 1/2) :
    Tendsto (fun d => (J d (N d) : ℝ) / d.choose (N d)) atTop (𝓝 ((1-a)/(1-2*a))) ∧
    Tendsto (fun d => (H d (N d) : ℝ) / d.choose (N d)) atTop (𝓝 ((1-a)/(1-2*a))) := by
  sorry

theorem fixed (N : ℕ) (pos : 0 < N) :
    (fun d : ℕ => (J d N : ℝ)) ~[atTop] (fun d => (d:ℝ)^N / N.factorial) ∧
    (fun d : ℕ => (H d N : ℝ)) ~[atTop] (fun d => (d:ℝ)^N / N.factorial) := by
  sorry

end Graviterra.Uniform

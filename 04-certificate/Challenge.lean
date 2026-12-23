module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
/-!
# Graviterra · Pairing a minimal positive spanning family
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Use only the zero sets of nonnegative relations. Every boundary relation
has at least two still unused zero coordinates. Two opposite directions
from a positive point give disjoint zero sets. An equality cut using
one coordinate from each preserves the invariant by adding the two
boundary relations, separately, to a new relation on that cut.
-/

noncomputable section
namespace Graviterra.PairSums
open Finset Module Submodule
variable {I V : Type*} [Fintype I] [Nonempty I] [AddCommGroup V] [Module ℝ V]

def Pairs (M : Finset (I × I)) (S : Finset I) :=
  (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def Equal (M : Finset (I × I)) (x : I → ℝ) := ∀ e ∈ M, x e.1 = x e.2

theorem pairing [FiniteDimensional ℝ V] (U : (I → ℝ) →ₗ[ℝ] V)
    (spans : ∀ y, ∃ x, (∀ i, 0 ≤ x i) ∧ U x = y)
    (minimal : ∀ i, ∃ y, ∀ x, (∀ j, 0 ≤ x j) → x i = 0 → U x ≠ y) :
    finrank ℝ V + 1 ≤ Fintype.card I ∧ Fintype.card I ≤ 2 * finrank ℝ V ∧
    ∃ M : Finset (I × I), Pairs M univ ∧
      M.card + finrank ℝ V + 1 = Fintype.card I ∧
      ∀ y, ∃ x, Equal M x ∧ (∀ i, 0 < x i) ∧ U x = y := by
  sorry

theorem compressed [DecidableEq I] [FiniteDimensional ℝ V] (u : I → V)
    (spans : ∀ y, ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i • u i = y)
    (minimal : ∀ i, ∃ y, ∀ x : I → ℝ, (∀ j, 0 ≤ x j) → x i = 0 → ∑ j, x j • u j ≠ y) :
    ∃ J : Finset I, J.card = finrank ℝ V + 1 ∧ ∃ B : J → Finset I,
      (∀ j, (B j).Nonempty ∧ (B j).card ≤ 2) ∧
      (∀ j k, j ≠ k → Disjoint (B j) (B k)) ∧ (univ.biUnion B = univ) ∧
      ∀ y, ∃ x : J → ℝ, (∀ j, 0 < x j) ∧ ∑ j, x j • (∑ i ∈ B j, u i) = y := by
  sorry

end Graviterra.PairSums
end

/-!
# Graviterra · Certificates from forced profile measurements
Michael J Reale, Ph.D. and ChatGPT Astra (AI).

A tight word restricts to a functional on the kernel of an exposing word.
A small feasible step would contradict exposure. Separating the range of
the resulting evaluation map from a simplex gives strictly positive
representations. Paired sums in the restricted space then lift to a
positive relation and a separating list of actual word measurements.
-/

noncomputable section
namespace Graviterra.Lift
open Finset Module
open scoped Classical

section Separation
variable {I X : Type*} [Fintype I] [Nonempty I] [AddCommGroup X] [Module ℝ X]

theorem positiveSpan (u : I → Dual ℝ X)
    (kill : ∀ x : X, (∀ i, u i x ≤ 0) → x = 0) :
    ∀ y : Dual ℝ X, ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • u i = y := by
  sorry

end Separation

variable {D : Type*} [Fintype D]
  {E S : Finset (D → ℕ)} {p c : D → ℕ} {v : D → ℝ}
  {H : (D → ℕ) → ℝ} {A : Finset (D → ℝ)}

/-- Reading at an integral word on a real profile. -/
def row (p : D → ℕ) : Dual ℝ (D → ℝ) where
  toFun x := ∑ i, (p i:ℝ) * x i
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => by ring

def Fits (E : Finset (D → ℕ)) (H : (D → ℕ) → ℝ) (A : Finset (D → ℝ)) : Prop :=
  (∀ p ∈ E, ∀ x ∈ A, row p x ≤ H p) ∧
  (∀ p ∈ E, ∃ x ∈ A, row p x = H p)

def Forces (E : Finset (D → ℕ)) (H : (D → ℕ) → ℝ) (v : D → ℝ) : Prop :=
  ∀ X : Finset (D → ℝ), X.Nonempty → Fits E H X → v ∈ X

/-- No nonzero tangent displacement can satisfy all these active inequalities. -/
def Blocks (c : D → ℕ) (S : Finset (D → ℕ)) : Prop :=
  ∀ y, row c y = 0 → (∀ p ∈ S, row p y ≤ 0) → y = 0

/-- The other tight words restricted to the kernel of the selected word. -/
def project (c : D → ℕ) (p : D → ℕ) : Dual ℝ (LinearMap.ker (row c)) :=
  (row p).domRestrict _

theorem exposing (ne : E.Nonempty) (f : Forces E H v) :
    ∃ c ∈ E, ∀ x, (∀ p ∈ E, row p x ≤ H p) → row c x = H c → x = v := by
  sorry

theorem select (ne : E.Nonempty) (data : Fits E H A) (f : Forces E H v) :
    ∃ c ∈ E, row c v = H c ∧ ∃ S ⊆ E, c ∉ S ∧ (∀ p ∈ S, row p v = H p) ∧
      Blocks c S ∧ ∀ p ∈ S, ¬ Blocks c (S.erase p) := by
  sorry

theorem projected [Nonempty S] (h : Blocks c S) (min : ∀ p ∈ S, ¬ Blocks c (S.erase p)) :
    let u := fun i : S => project c i.val
    (∀ y, ∃ x : S → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i • u i = y) ∧
    (∀ i, ∃ y, ∀ x : S → ℝ, (∀ j, 0 ≤ x j) → x i = 0 → ∑ j, x j • u j ≠ y) := by
  sorry

theorem counts (hd : 2 ≤ Fintype.card D) (nz : c ≠ 0)
    (h : Blocks c S) (min : ∀ p ∈ S, ¬ Blocks c (S.erase p)) :
    Fintype.card D ≤ S.card ∧ S.card + 2 ≤ 2*Fintype.card D := by
  sorry

theorem lower (hd : 2 ≤ Fintype.card D) (ne : E.Nonempty)
    (nz : ∀ p ∈ E, p ≠ 0) (data : Fits E H A) (f : Forces E H v) :
    Fintype.card D + 1 ≤ E.card := by
  sorry

theorem unpaired (hd : 2 ≤ Fintype.card D) (ne : E.Nonempty)
    (nz : ∀ p ∈ E, p ≠ 0) (data : Fits E H A) (f : Forces E H v) :
    ∃ T ⊆ E, T.card ≤ 2*Fintype.card D - 1 ∧ Forces T H v := by
  sorry

/-- Replace each block by the sum of its integral count words. -/
def joinWords (S : Finset (D → ℕ)) (T : Finset S) : D → ℕ :=
  ∑ i ∈ T, i.val

section Compression
variable {J : Type*} [Fintype J] {B : J → Finset S}

def Partition (S : Finset (D → ℕ)) (B : J → Finset S) : Prop :=
  (∀ j, (B j).Nonempty ∧ (B j).card ≤ 2) ∧
  (∀ j k, j ≠ k → Disjoint (B j) (B k)) ∧ univ.biUnion B = univ

def Covers (c : D → ℕ) (S : Finset (D → ℕ)) (B : J → Finset S) : Prop :=
  ∀ y : Dual ℝ (LinearMap.ker (row c)), ∃ a : J → ℝ, (∀ j, 0 < a j) ∧
    ∑ j, a j • (∑ i ∈ B j, project c i.val) = y

theorem positiveLift [Nonempty J] (cn : c ≠ 0) (nz : ∀ p ∈ S, p ≠ 0)
    (parts : Partition S B) (cover : Covers c S B) :
    ∃ b : J → ℝ, (∀ j, 0 < b j) ∧
      ∑ j, b j • row (joinWords S (B j)) = row c := by
  sorry

theorem independent (hb : Blocks c S) (cover : Covers c S B)
    (size : Fintype.card J = Fintype.card D)
    {a : J → ℝ} (eq : ∑ j, a j • row (joinWords S (B j)) = row c) :
    LinearIndependent ℝ (fun j => row (joinWords S (B j))) := by
  sorry

end Compression

theorem certificates (hd : 2 ≤ Fintype.card D) (ne : E.Nonempty)
    (nz : ∀ p ∈ E, p ≠ 0) (data : Fits E H A) (f : Forces E H v) :
    ∃ c ∈ E, row c v = H c ∧ ∃ S ⊆ E, c ∉ S ∧
      (∀ p ∈ S, row p v = H p) ∧
      (insert c S).card ≤ 2*Fintype.card D - 1 ∧ Forces (insert c S) H v ∧
      ∃ J : Finset S, J.card = Fintype.card D ∧ ∃ B : J → Finset S, Partition S B ∧
        let b := fun j => joinWords S (B j)
        let P := insert c (univ.image b)
        P.card = Fintype.card D + 1 ∧
        Fits P (fun p => row p v) A ∧ Forces P (fun p => row p v) v ∧
        (∀ j, row (b j) v = ∑ i ∈ B j, H i.val) ∧
        LinearIndependent ℝ (fun j => row (b j)) ∧
        ∃ a : J → ℝ, (∀ j, 0 < a j) ∧ (∑ j, a j • row (b j)) = row c ∧
          H c = ∑ j, a j * (∑ i ∈ B j, H i.val) := by
  sorry

theorem oneProbe [Unique D] (ne : E.Nonempty) (nz : ∀ p ∈ E, p ≠ 0)
    (data : Fits E H A) (f : Forces E H v) :
    ∃ c ∈ E, Forces {c} H v := by
  sorry

section Verification
variable {J : Type*} [Fintype J] {b : J → D → ℕ} {a : J → ℝ}

theorem coordinates :
    (∑ j, a j • row (b j)) = row c ↔
    ∀ i, (c i:ℝ) = ∑ j, a j * (b j i:ℝ) := by
  sorry

theorem verify (hc : c ∈ E) (sub : ∀ j, b j ∈ E) (data : Fits E H A)
    (size : Fintype.card J = Fintype.card D)
    (ind : LinearIndependent ℝ (fun j => row (b j)))
    (pos : ∀ j, 0 < a j)
    (vector : ∀ i, (c i:ℝ) = ∑ j, a j * (b j i:ℝ))
    (height : H c = ∑ j, a j * H (b j)) :
    ∃ v : D → ℝ, (∀ j, row (b j) v = H (b j)) ∧
      (∀ x, (∀ j, row (b j) x = H (b j)) → x = v) ∧ Forces E H v := by
  sorry

end Verification
end Graviterra.Lift

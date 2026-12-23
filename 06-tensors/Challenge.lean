module
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Sharp reconstruction from tensor powers and projector moments
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The tensor power uses the free module on tuples modulo multilinearity.
The projector model uses symmetric idempotent real arrays with their Borel
sigma algebra. Each order shares one draw across all tensor slots.
-/

noncomputable section
open Set Function Finsupp Module MeasureTheory
namespace Graviterra.TensorDetection
universe u v w
section TensorSpace
variable (K : Type u) [CommRing K] (V : Type v) [AddCommGroup V] [Module K V] (I : Type w)


/-- One additivity or scalar rule at a single slot. -/
inductive Relation: ((I → V) →₀ K) → Prop
  | add [DecidableEq I] (x : I → V) (i : I) (a b : V) : Relation
      (single (update x i (a+b)) 1 - (single (update x i a) 1 + single (update x i b) 1))
  | smul [DecidableEq I] (x : I → V) (i : I) (r : K) (a : V) : Relation
      (single (update x i (r • a)) 1 - r • single (update x i a) 1)

/-- The span of all slot relations. -/
def relations : Submodule K ((I → V) →₀ K) := Submodule.span K {x | Relation K V I x}

/-- The algebraic tensor space, as a quotient. -/
abbrev Tensor := ((I → V) →₀ K) ⧸ relations K V I

variable {V I}

/-- Pure tensor of a tuple. -/
def word : MultilinearMap (RingHom.id K) (fun _ : I => V) (Tensor K V I) where
  toFun x := (relations K V I).mkQ (single x 1)
  map_update_add' x i a b := by
    rw [← map_add,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Relation.add x i a b)
  map_update_smul' x i r a := by
    rw [← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Relation.smul x i r a)

end TensorSpace
section Order
variable {α : Type v} [PartialOrder α]

/-- All subspaces contained in some member. -/
def down (S : Set α) := {a | ∃ b ∈ S, a ≤ b}
/-- The maximal members of a family. -/
def peaks (S : Set α) := {a | Maximal (· ∈ S) a}

/-- Nonempty finite set of cofinal maximal members. -/
structure Based (S : Set α) : Prop where
  finite : (peaks S).Finite
  nonempty : (peaks S).Nonempty
  covers : S ⊆ down (peaks S)

end Order
section Subspaces
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {S T : Set (Submodule K V)} {C : Submodule K V} {n : ℕ}

/-- Span of pure tensors drawn from one subspace. -/
def power (I : Type w) (A : Submodule K V) : Submodule K (Tensor K V I) :=
  Submodule.span K ((word K) '' {x : I → V | ∀ i, x i ∈ A})

/-- Sum of powers with the alternative held fixed across slots. -/
def record (I : Type w) (S : Set (Submodule K V)) : Submodule K (Tensor K V I) :=
  ⨆ A ∈ S, power I A

/-- Sequence of positive orders starting with order one. -/
def grades (S : Set (Submodule K V)) (n : ℕ) := record (Fin (n+1)) S

/-- All subspaces whose powers lie within the given bounds. -/
def decode (W : (n : ℕ) → Submodule K (Tensor K V (Fin (n+1)))) : Set (Submodule K V) :=
  {C | ∀ n, power (Fin (n+1)) C ≤ W n}

theorem empty_eq_zero (I : Type w) [Nonempty I] :
    record I (∅ : Set (Submodule K V)) = record I ({⊥} : Set (Submodule K V)) := by
  sorry

theorem adjunction (W : (n : ℕ) → Submodule K (Tensor K V (Fin (n+1)))) :
    grades S ≤ W ↔ S ⊆ decode W := by
  sorry

theorem recover (h : Based S) (size : (peaks S).ncard ≤ n) :
    power (Fin n) C ≤ record (Fin n) S ↔ C ∈ down S := by
  sorry

theorem degree_le (h : Based S) (size : (peaks S).ncard ≤ n) :
    record (Fin n) T ≤ record (Fin n) S ↔ down T ⊆ down S := by
  sorry

theorem degree_eq (hs : Based S) (ht : Based T)
    (s : (peaks S).ncard ≤ n) (t : (peaks T).ncard ≤ n) :
    record (Fin n) S = record (Fin n) T ↔ peaks S = peaks T := by
  sorry

theorem decode_grades (h : Based S) : decode (grades S) = down S := by
  sorry

theorem closure_record (S : Set (Submodule K V)) :
    grades (decode (grades S)) = grades S := by
  sorry

theorem finite_recovery (hs : S.Finite) (ne : S.Nonempty) (size : (peaks S).ncard ≤ n) :
    power (Fin n) C ≤ record (Fin n) S ↔ ∃ A ∈ S, C ≤ A := by
  sorry

theorem finite_classification (hs : S.Finite) (ns : S.Nonempty)
    (ht : T.Finite) (nt : T.Nonempty) :
    (∀ n : ℕ, 0 < n → record (Fin n) S = record (Fin n) T) ↔ peaks S = peaks T := by
  sorry

theorem two_families (K : Type u) [Field K] (m : ℕ) (hm : 2 ≤ m) :
    ∃ S T : Set (Submodule K (Fin m → K)), S.Finite ∧ T.Finite ∧
      peaks S = S ∧ peaks T = T ∧ S.ncard = m ∧ T.ncard = m ∧ S ≠ T ∧
      (∀ n : ℕ, n < m → record (Fin n) S = record (Fin n) T) ∧
      record (Fin m) S ≠ record (Fin m) T := by
  sorry

theorem fresh (I : Type w) [Fintype I] (S : Set (Submodule K V)) :
    Submodule.span K {y | ∃ x : I → V, (∀ i, ∃ A ∈ S, x i ∈ A) ∧ word K x = y} =
      power I (sSup S) := by
  sorry

theorem closure (S : Set (Submodule K V)) :
    S ⊆ decode (grades S) ∧
    (∀ T : Set (Submodule K V), S ⊆ T → decode (grades S) ⊆ decode (grades T)) ∧
    decode (grades (decode (grades S))) = decode (grades S) := by
  sorry

variable {A : Submodule K V} in
theorem greatest (I : Type w) (h : A ∈ S) (le : ∀ B ∈ S, B ≤ A) :
    record I S = power I A := by
  sorry

theorem unrestricted (hs : Based S)
    (positive : ∃ A ∈ S, A ≠ ⊥) (fin : ∀ A ∈ peaks S, FiniteDimensional K A)
    {d : ℕ} (dim : ∀ A ∈ peaks S, finrank K A ≤ d)
    (size : max (max (peaks S).ncard d) (d + (peaks S).ncard - 2) ≤ n)
    (eq : record (Fin n) T = record (Fin n) S) : down T = down S := by
  sorry

variable [FiniteDimensional K V] in
theorem finiteFamilyCriterion (S : Set (Submodule K V)) :
    (∃ N : ℕ, ∀ T, (∀ k : ℕ, 0 < k → k ≤ N → record (Fin k) T = record (Fin k) S) →
      grades T = grades S) ↔ (peaks S).Finite := by
  sorry

end Subspaces
namespace Law
/-- Symmetric idempotent arrays, including zero. -/
abbrev Projection (I : Type v) [Fintype I] :=
  {p : I → I → ℝ // (∀ i j, p i j = p j i) ∧ (∀ i j, ∑ k, p i k * p k j = p i j)}

namespace Projection
section Moments
variable {I : Type v} [Fintype I] {s : Finset (Projection I)} {n : ℕ}
  {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Matrix entry as a scalar test. -/
def entry (a : I × I) (x : Projection I) := x.val a.1 a.2

/-- Squared Frobenius distance. -/
def discrepancy (q x : Projection I) :=
  ∑ i, ∑ j, (x.val i j - q.val i j)^2

/-- Expected tensor operator in the standard basis. -/
def moment (μ : Measure (Projection I)) (n : ℕ) :
    Matrix (Fin n → I) (Fin n → I) ℝ :=
  Matrix.of fun a b => ∫ x, ∏ j, x.val (a j) (b j) ∂μ

theorem recover (support : ∀ᵐ x ∂μ, x ∈ s) (size : s.card ≤ n)
    (h : moment μ n = moment ν n) : μ = ν := by
  sorry

end Moments
section Contract
variable {I : Type v} [Fintype I] {μ ν : Measure (Projection I)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m n : ℕ}

theorem lower (eq : moment μ n = moment ν n) (le : m ≤ n) :
    moment μ m = moment ν m := by
  sorry

/-- Matrix action of a projector. -/
def act (p : Projection I) : Module.End ℝ (I → ℝ) where
  toFun v i := ∑ j, p.val i j * v j
  map_add' v w := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Contract
section Planar
variable {I : Type v} [DecidableEq I] [Fintype I] (u v : I)

/-- A vector with coordinates one and t in the chosen plane. -/
def direction (t : ℝ) (i : I) := if i = u then 1 else if i = v then t else 0

variable {u v}

theorem length_sq (h : u ≠ v) (t : ℝ) :
    ∑ i, (direction u v t i)^2 = 1 + t^2 := by
  have eq (i : I) : (direction u v t i)^2 =
      (if i = u then (1 : ℝ) else 0) + (if i = v then t^2 else 0) := by
    by_cases hu : i = u
    · simp [direction,hu,h]
    by_cases hv : i = v <;> simp [direction,hu,hv,Ne.symm h]
  simp_rw [eq,Finset.sum_add_distrib]
  simp

theorem denom (t : ℝ) : 1 + t^2 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)).ne'

/-- Orthogonal projection onto the slope t line. -/
def line (h : u ≠ v) (t : ℝ) : Projection I := by
  let d := direction u v t
  let c := 1 + t^2
  refine ⟨fun i j => d i * d j / c, fun i j => congrArg (· / c) (mul_comm (d i) (d j)),?_⟩
  intro i j
  have a (k : I) :
      d i * d k / c * (d k * d j / c) = (d i * d j / c / c) * (d k)^2 := by ring
  simp_rw [a,← Finset.mul_sum]
  have e : ∑ k, (d k)^2 = c := length_sq h t
  rw [e,div_mul_cancel₀ _ (show c ≠ 0 from denom t)]

end Planar
section Slopes
variable {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J] {u v : I} {n : ℕ}

theorem prescribed (h : u ≠ v) (t : J → ℝ) (inj : Function.Injective t)
    (size : Fintype.card J = 2*(n+1)) :
    ∃ (μ ν : Measure (Projection I)) (s r : Finset (Projection I)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      (∀ᵐ x ∂μ, x ∈ s) ∧ (∀ᵐ x ∂ν, x ∈ r) ∧
      (∀ x ∈ s, 0 < μ.real {x}) ∧ (∀ x ∈ r, 0 < ν.real {x}) ∧
      s.card = n+1 ∧ r.card = n+1 ∧ Disjoint s r ∧
      (∀ x, x ∈ s ∨ x ∈ r ↔ ∃ j, line h (t j) = x) ∧
      (∀ k, moment μ k = moment ν k ↔ k ≤ n) := by
  sorry

end Slopes
section Weights
variable {n : ℕ} {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {u v : I}

/-- Signed Lagrange weight prior to normalization. -/
def residue (t : J → ℝ) (n : ℕ) (i : J) :=
  (1+(t i)^2)^n / ∏ j ∈ Finset.univ.erase i, (t i - t j)

theorem residue_ne (t : J → ℝ) (inj : Function.Injective t) (i : J) :
    residue t n i ≠ 0 := by
  sorry

theorem residue_vanishes (h : u ≠ v) (t : J → ℝ) (inj : Function.Injective t)
    (size : Fintype.card J = 2*(n+1)) {k : ℕ} (le : k ≤ n) (a b : Fin k → I) :
    ∑ i, residue t n i * ∏ j, (line h (t i)).val (a j) (b j) = 0 := by
  sorry

theorem four_slopes :
    let xx := fun t : ℝ => 1/(1+t^2)
    let xy := fun t : ℝ => t/(1+t^2)
    let yy := fun t : ℝ => t^2/(1+t^2)
    let left := fun f : ℝ → ℝ => (4*f (-1) + 5*f 2)/9
    let right := fun f : ℝ → ℝ => (5*f (-2) + 4*f 1)/9
    left xx = 1/3 ∧ right xx = 1/3 ∧ left xy = 0 ∧ right xy = 0 ∧
    left yy = 2/3 ∧ right yy = 2/3 ∧ left (xx * xy) = -1/15 ∧ right (xx * xy) = 1/15 := by
  sorry

end Weights
variable {I : Type*} [Fintype I]

theorem finiteLawCriterion (μ : Measure (Projection I)) [IsProbabilityMeasure μ] :
    (∃ n : ℕ, ∀ ν : Measure (Projection I), IsProbabilityMeasure ν →
      (∀ k ≤ n, moment μ k = moment ν k) → μ = ν) ↔
    ∃ s : Finset (Projection I), ∀ᵐ x ∂μ, x ∈ s := by
  sorry

theorem allMoments {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n, moment μ n = moment ν n) : μ = ν := by
  sorry

theorem matrixRange {μ : Measure (Projection I)} [IsProbabilityMeasure μ]
    {s : Finset (Projection I)} (sup : ∀ᵐ x ∂μ, x ∈ s)
    (pos : ∀ x ∈ s, 0 < μ.real {x}) (n : ℕ) (T : Module.End ℝ (Tensor ℝ (I → ℝ) (Fin n)))
    (matrix : ∀ b : Fin n → I, T (word ℝ (Pi.basisFun ℝ I ∘ b)) =
      ∑ a, moment μ n a b • word ℝ (Pi.basisFun ℝ I ∘ a)) :
    LinearMap.range T = record (Fin n) ((fun p => LinearMap.range (act p)) '' (s : Set (Projection I))) := by
  sorry

theorem sharpOrder (I : Type*) [Fintype I] [Nontrivial I] {m k : ℕ} (hm : 0 < m) :
    (∀ (μ ν : Measure (Projection I)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (s : Finset (Projection I)), (∀ᵐ x ∂μ, x ∈ s) → s.card ≤ m →
      moment μ k = moment ν k → μ = ν) ↔ m ≤ k := by
  sorry

theorem scalarLaw [Unique I] {μ ν : Measure (Projection I)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : moment μ 1 = moment ν 1) :
    μ = ν := by
  sorry

/-- Labelled block diagonal projection. -/
def block {J : Type*} [Fintype J] [DecidableEq J] (p : J → Projection I) :
    Projection (J × I) := by
  refine ⟨fun i j => if i.1 = j.1 then (p i.1).val i.2 j.2 else 0,?_,?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases h : i = j
    · subst j
      simpa using (p i).property.1 a b
    simp [h,Ne.symm h]
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    simp [ite_mul,eq_comm, (p i).property.2]
  simp [ite_mul,h]

theorem flagLaw {J : Type*} [Fintype J] [DecidableEq J]
    {μ ν : Measure (J → Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Finset (J → Projection I)} {n : ℕ}
    (sup : ∀ᵐ p ∂μ, p ∈ s) (size : s.card ≤ n)
    (h : moment (μ.map block) n = moment (ν.map block) n) : μ = ν := by
  sorry

/-- Quadratic form on an arbitrary vector. -/
def quad (v : I → ℝ) : Projection I → ℝ :=
  ∑ i, ∑ j, (v i * v j) • entry (i,j)

/-- A real unit vector. -/
abbrev Setting (I : Type*) [Fintype I] := {v : I → ℝ // ∑ i, v i ^ 2 = 1}

/-- Single-setting success probability. -/
def response (v : Setting I) := quad v.val

theorem observation {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) :
    moment μ n = moment ν n ↔ ∀ v : Fin n → Setting I,
      (∫ p, ∏ j, response (v j) p ∂μ) = ∫ p, ∏ j, response (v j) p ∂ν := by
  sorry

theorem response_sq (v : Setting I) (p : Projection I) :
    response v p = ∑ i, (act p v.val i)^2 := by
  sorry

theorem response_bounds (v : Setting I) (p : Projection I) :
    0 ≤ response v p ∧ response v p ≤ 1 := by
  sorry

theorem massFormula [DecidableEq (Projection I)]
    {μ : Measure (Projection I)} [IsProbabilityMeasure μ]
    {s : Finset (Projection I)} (sup : ∀ᵐ p ∂μ, p ∈ s) (q : Projection I) (hq : q ∈ s) :
    0 < (∏ x ∈ s.erase q, discrepancy x q) ∧
    μ.real {q} = (∫ p, ∏ x ∈ s.erase q, discrepancy x p ∂μ) /
      (∏ x ∈ s.erase q, discrepancy x q) := by
  sorry

theorem mismatch (q p : Projection I) (diag : ∀ i j, i ≠ j → q.val i j = 0) :
    discrepancy q p = ∑ i, if q.val i i = 1 then 1 - p.val i i else p.val i i := by
  sorry

/-- Embedding of the projectors in a Euclidean sphere. -/
def point [DecidableEq I] (p : Projection I) (i j : I) :=
  (2 * p.val i j - if j = i then 1 else 0) / Real.sqrt (Fintype.card I)

theorem sphere [DecidableEq I] [Nonempty I] (p q : Projection I) :
    ∑ i, ∑ j, point p i j * point q i j =
      1 - 2 * discrepancy q p / Fintype.card I := by
  sorry

theorem sphere_unit [DecidableEq I] [Nonempty I] (p : Projection I) :
    ∑ i, ∑ j, (point p i j)^2 = 1 := by
  sorry

theorem nestedWeights {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (z l h : Projection I) (x y : Setting I)
    (xt : response x z = 0 ∧ response x l = 1 ∧ response x h = 1)
    (yt : response y z = 0 ∧ response y l = 0 ∧ response y h = 1)
    (sm : ∀ᵐ p ∂μ, p = z ∨ p = l ∨ p = h)
    (sn : ∀ᵐ p ∂ν, p = z ∨ p = l ∨ p = h)
    (eq : moment μ 1 = moment ν 1) : μ = ν := by
  sorry

theorem residue_sign {J : Type*} [Fintype J] [DecidableEq J]
    (t : J → ℝ) (n : ℕ) (i : J) :
    residue t n i = (-1)^((Finset.univ.erase i).filter (fun j => t i < t j)).card *
      ((1+(t i)^2)^n / ∏ j ∈ Finset.univ.erase i, |t i - t j|) := by
  sorry

end Projection
end Law
section Lower
variable {K : Type u} [Field K]

theorem sharpMulti {d h : ℕ} (hd : 2 ≤ d) (s : Finset K) (hs : s.card + 1 = h) :
    ∃ S T : Set (Submodule K ((Fin d → K) × K)),
      S.Finite ∧ T.Finite ∧ peaks S = S ∧ S.ncard = h ∧ (∀ A ∈ S, finrank K A = d) ∧
      down S ≠ down T ∧ ∀ n < max (max h d) (d+h-2), record (Fin n) S = record (Fin n) T := by
  sorry

theorem sharpLines (s : Finset K) (hs : 0 < s.card) :
    ∃ S T : Set (Submodule K ((Fin 1 → K) × K)),
      S.Finite ∧ T.Finite ∧ peaks S = S ∧ peaks T = T ∧ S.ncard = s.card ∧ T.ncard = s.card ∧
      (∀ A ∈ S ∪ T, finrank K A = 1) ∧ down S ≠ down T ∧
      ∀ n < s.card, record (Fin n) S = record (Fin n) T := by
  sorry

end Lower
namespace Law.Projection

theorem lagrangeLaws {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {u v : I} {n : ℕ} (h : u ≠ v) (t : J → ℝ) (inj : Function.Injective t)
    (size : Fintype.card J = 2*(n+1)) :
    let p := fun j => line h (t j)
    let w := residue t n
    let s := Finset.univ.filter (fun j => 0 < w j)
    let c := ∑ j ∈ s, w j
    let μ := ∑ j ∈ s, ENNReal.ofReal (w j / c) • Measure.dirac (p j)
    let ν := ∑ j ∈ sᶜ, ENNReal.ofReal (-w j / c) • Measure.dirac (p j)
    0 < c ∧ (∑ j ∈ sᶜ, -w j) = c ∧ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      s.card = n+1 ∧ sᶜ.card = n+1 ∧
      (∀ k, moment μ k = moment ν k ↔ k ≤ n) := by
  sorry

end Law.Projection
end Graviterra.TensorDetection
namespace Graviterra.TensorDetection.Law.Projection
open Finset MeasureTheory
open scoped Classical
universe trialI
variable {I : Type trialI} [Fintype I] {n : ℕ}

def bitProb (v : Setting I) (p : Projection I) (b : Bool) : ℝ :=
  if b then response v p else 1 - response v p

def outcome (v : Fin n → Setting I) (p : Projection I) (b : Fin n → Bool) : ℝ :=
  ∏ j, bitProb (v j) p (b j)

theorem bit_bounds (v : Setting I) (p : Projection I) (b : Bool) :
    0 ≤ bitProb v p b ∧ bitProb v p b ≤ 1 := by
  sorry

theorem response_measurable (v : Setting I) : Measurable (response v) := by
  sorry

theorem independent_trials (v : Fin n → Setting I) (p : Projection I)
    (mask : Fin n → Set Bool) :
    (∑ b : Fin n → Bool, if ∀ i, b i ∈ mask i then outcome v p b else 0) =
    ∏ i, ∑ z : Bool, if z ∈ mask i then bitProb (v i) p z else 0 := by
  sorry

theorem conditional_mass (v : Fin n → Setting I) (p : Projection I) :
    (∀ b, 0 ≤ outcome v p b) ∧ (∑ b, outcome v p b) = 1 := by
  sorry

theorem mixture_mass (μ : Measure (Projection I)) [IsProbabilityMeasure μ]
    (v : Fin n → Setting I) :
    (∀ b, 0 ≤ (∫ p, outcome v p b ∂μ)) ∧ (∑ b, (∫ p, outcome v p b ∂μ)) = 1 := by
  sorry

theorem success_iff {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) : moment μ n = moment ν n ↔
      ∀ v : Fin n → Setting I, (∫ p, outcome v p (fun _ => true) ∂μ) = (∫ p, outcome v p (fun _ => true) ∂ν) := by
  sorry

theorem recover_trials {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Finset (Projection I)} (sup : ∀ᵐ p ∂μ, p ∈ s) (size : s.card ≤ n)
    (eq : ∀ v : Fin n → Setting I, (∫ p, outcome v p (fun _ => true) ∂μ) = (∫ p, outcome v p (fun _ => true) ∂ν)) :
    μ = ν := by
  sorry

theorem nested {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z l h : Projection I) (hz : act z = 0)
    (ne : LinearMap.range (act l) ≠ ⊥)
    (lt : LinearMap.range (act l) < LinearMap.range (act h))
    (sm : ∀ᵐ p ∂μ, p = z ∨ p = l ∨ p = h)
    (sn : ∀ᵐ p ∂ν, p = z ∨ p = l ∨ p = h)
    (eq : moment μ 1 = moment ν 1) : μ = ν := by
  sorry

end Graviterra.TensorDetection.Law.Projection
namespace Graviterra.TensorDetection.Law.Projection
open Finset
open scoped Classical
universe ev
variable {I : Type ev} [Fintype I] {n : ℕ}

theorem eigen_error (q p : Projection I) (v : Setting I)
    (eig : act q v.val = 0 ∨ act q v.val = v.val) :
    ∑ i, (act p v.val i - act q v.val i)^2 =
      bitProb v p (decide (act q v.val = 0)) := by
  sorry

theorem eigen_test (q : Projection I) :
    ∃ v : I → Setting I,
      (∀ i j, (∑ k, (v j).val k * (v i).val k) = if i = j then 1 else 0) ∧
      (∀ i, act q (v i).val = 0 ∨ act q (v i).val = (v i).val) ∧
      ∀ p, discrepancy q p = ∑ i, bitProb (v i) p (decide (act q (v i).val = 0)) := by
  sorry

theorem independent_mismatch (q : Fin n → Projection I) :
    ∃ v : Fin n → I → Setting I,
      (∀ t i j, (∑ k, (v t j).val k * (v t i).val k) = if i = j then 1 else 0) ∧
      (∀ t i, act (q t) (v t i).val = 0 ∨ act (q t) (v t i).val = (v t i).val) ∧
      ∀ p, (∏ t, discrepancy (q t) p) =
        ∑ a : Fin n → I, outcome (fun t => v t (a t)) p
          (fun t => decide (act (q t) (v t (a t)).val = 0)) := by
  sorry

theorem uniform_mismatch [Nonempty I] (q : Fin n → Projection I) :
    ∃ v : Fin n → I → Setting I,
      (∀ t i j, (∑ k, (v t j).val k * (v t i).val k) = if i = j then 1 else 0) ∧
      (∀ t i, act (q t) (v t i).val = 0 ∨ act (q t) (v t i).val = (v t i).val) ∧
      ∀ p, ((∑ a : Fin n → I, outcome (fun t => v t (a t)) p
          (fun t => decide (act (q t) (v t (a t)).val = 0))) /
          (Fintype.card (Fin n → I) : ℝ)) =
        ∏ t, discrepancy (q t) p / (Fintype.card I : ℝ) := by
  sorry

end Graviterra.TensorDetection.Law.Projection

open MeasureTheory Module
open scoped Classical
namespace Graviterra.TensorDetection
universe ku iu

theorem finite_plane (K : Type ku) [Field K] [Finite K] :
    let L := {B : Submodule K (Fin 2 → K) | finrank K B = 1}
    L.Finite ∧ (∀ x : Fin 2 → K, ∃ B ∈ L, x ∈ B) ∧
      ¬ power (Fin 2) (⊤ : Submodule K (Fin 2 → K)) ≤ record (Fin 2) L := by
  sorry
namespace Law.Projection
variable {I : Type iu} [Fintype I] {n : ℕ}
theorem average_mismatch [Nonempty I] (q : Fin n → Projection I) :
    ∃ v : Fin n → I → Setting I,
      (∀ t i j, (∑ k, (v t j).val k * (v t i).val k) = if i = j then 1 else 0) ∧
      (∀ t i, act (q t) (v t i).val = 0 ∨ act (q t) (v t i).val = (v t i).val) ∧
      ∀ (μ : Measure (Projection I)) [IsProbabilityMeasure μ],
      (∫ p, ∏ t, discrepancy (q t) p ∂μ) =
        (Fintype.card I : ℝ)^n *
          ((∑ a : Fin n → I, ∫ p, outcome (fun t => v t (a t)) p
            (fun t => decide (act (q t) (v t (a t)).val = 0)) ∂μ) /
              (Fintype.card (Fin n → I) : ℝ)) := by
  sorry
end Law.Projection
end Graviterra.TensorDetection

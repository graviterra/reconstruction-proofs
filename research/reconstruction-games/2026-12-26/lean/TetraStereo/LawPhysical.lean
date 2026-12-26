module
public import TetraStereo.LawExact
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Graviterra · Prescribed laws in aggregate and difference coordinates. -/
@[expose] public noncomputable section
open Finset Module Graviterra.Absorption
open scoped Classical IntermediateField
namespace Graviterra.Laws
variable {I : Type} [Fintype I] {α : ℝ} {Q : I → I → ℚ} {D : Option I → Option I → ℚ}

variable [DecidableEq I]

def pack (a : I) (x : Option I → ℝ) : Option I → ℝ
  | none => (x none-x (some a))/2
  | some i => x (some i) + if i=a then x none else 0

def pull {K : Type} [Field K] (a : I) (x : Option I → K) : Option I → K
  | none => x none - x (some a)
  | some i => if i=a then (x none+x (some a))/2 else x (some i)

def transform (a : I) (B : Option I → Option I → ℚ) (i j : Option I) :=
  pull a (fun k => pull a (B k) j) i

def plain (a : I) (k : Option I) := k.getD a
def physical (a : I) (i j : Option I) := coarse a (plain a i) (plain a j)

omit [Fintype I] in
theorem physical_eq (a : I) : transform a (physical a) = extQ (coarse a) := by
  have h (i : Option I) : pull a (physical a i) = augment (coarse a (plain a i)) 0 := by
    ext j
    cases j with
    | none => simp [pull,augment,physical,plain]
    | some j =>
      by_cases e : j=a
      · subst j
        simp [physical,plain,pull,augment]
      · simp [physical,plain,pull,augment,e]
  ext i j
  simp only [transform,h]
  cases i with
  | none => cases j <;> simp [pull,plain,extQ,augment]
  | some i =>
    by_cases e : i=a
    · subst i; cases j <;> simp [pull,plain,extQ,augment]
    · cases j <;> simp [pull,plain,extQ,augment,e]

omit [Fintype I] in
theorem transform_tr (a : I) : tr (transform a D) = transform a (tr D) := by
  ext i j
  cases i <;> cases j <;> simp only [tr,transform,pull] <;> (try split_ifs) <;> ring

omit [Fintype I] in
theorem physical_tr (a : I) : tr (physical a) = physical a := by
  ext i j
  exact congrFun (congrFun (coarse_trans a) (plain a i)) (plain a j)

theorem pack_sum (a : I) (x : Option I → ℝ) : ∑ i, agg (pack a x) i = ∑ i, x i := by
  simp [pack,agg,Fintype.sum_option,sum_add_distrib,add_comm]

omit [Fintype I] in
theorem pack_equiv (a : I) : Function.Bijective (pack a) := by
  let un (z : Option I → ℝ) := augment
    (fun i => if i=a then z (some a)/2-z none else z (some i)) (z none+z (some a)/2)
  have l : Function.LeftInverse un (pack a) := by
    intro z
    ext i
    cases i with
    | none => simp [un,augment,pack];ring
    | some i =>
      by_cases h : i=a
      · subst i; simp [un,augment,pack];ring
      · simp [un,augment,pack,h]
  have r : Function.RightInverse un (pack a) := by
    intro z
    ext i
    cases i with
    | none => simp [un,augment,pack];ring
    | some i =>
      by_cases h : i=a
      · subst i; simp [un,augment,pack];ring
      · simp [un,augment,pack,h]
  exact ⟨l.injective,r.surjective⟩

omit [Fintype I] in
theorem pull_inj (a : I) {x y : Option I → ℝ} (h : pull a x = pull a y) : x = y := by
  have e := congrFun h none
  have f := congrFun h (some a)
  simp [pull] at e f
  ext i
  cases i with
  | none => linarith
  | some i =>
    by_cases he : i=a
    · rw [he];linarith
    · simpa [pull,he] using congrFun h (some i)

theorem pack_pair (a : I) (f : Option I → ℚ) (y : Option I → ℝ) :
    ∑ i, ((pull a f i : ℚ) : ℝ) * pack a y i = ∑ i, (f i:ℝ) * y i := by
  have e (i : I) : ((pull a f (some i) : ℚ) : ℝ)*pack a y (some i) =
      (f (some i):ℝ)*y (some i) + if i=a then
        ((f none:ℝ)+f (some a))/2*(y (some a)+y none) - f (some a)*y (some a) else 0 := by
    by_cases h : i=a
    · subst i; simp [pull,pack]
    · simp [pull,pack,h]
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  simp [pull,pack];ring

theorem transformed (a : I) (y : Option I → ℝ) :
    linQ (transform a D) (pack a y) = pull a (linQ D y) := by
  ext i
  cases i with
  | none =>
    simp only [linQ,transform,pull.eq_1,Rat.cast_sub,sub_mul,sum_sub_distrib,pack_pair]
  | some i =>
    by_cases e : i = a
    · subst i
      simp only [linQ,transform,pull.eq_2,↓reduceIte,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,
        div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,pack_pair]
    · simp only [linQ,transform,pull.eq_2,e,↓reduceIte,pack_pair]

theorem physical_whole (a : I) (x : Option I → ℝ) :
    whole α (transform a D) (extQ (coarse a)) (pack a x) ↔ whole α D (physical a) x := by
  have e : pull a (α • linQ (physical a) x) = α • pull a (linQ (physical a) x) := by
    ext i; cases i <;> simp only [pull,Pi.smul_apply,smul_eq_mul] <;> (try split_ifs) <;> ring
  rw [← physical_eq]
  change (∀ i, linQ _ _ i = (α • linQ _ _) i) ↔ (∀ i, linQ _ _ i = (α • linQ _ _) i)
  rw [← funext_iff,← funext_iff,transformed,transformed,← e]
  exact ⟨pull_inj _,congrArg (pull _)⟩

end Graviterra.Laws


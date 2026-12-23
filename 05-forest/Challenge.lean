module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Fintype.Option

/-! Graviterra · Weighted paths, joint margins and integer delay.
Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/

open Finset
namespace Graviterra.Delay

public theorem no_split :
    let q : Fin 3 → Fin 3 → ℕ := ![![0,4,1],![4,0,0],![1,0,0]]
    let g : Fin 3 → Fin 4 → ℝ := ![![1,1/16,-1/4,-1/16],![-3,0,1,0],![-1,0,0,1]]
    let w : Fin 4 → ℕ := ![1,3,4,2]
    let N : Fin 3 → ℕ := ![4,4,2]
    let count (f x : Fin 3 → ℕ) := Function.Injective f ∧
      ∀ i, x i = 1 + ∑ j, if f j < f i then q i j * x j else 0
    let x : Fin 3 → ℕ := ![1,5,2]
    let y : Fin 3 → ℕ := ![6,1,1]
    (∀ i j, g i j ≤ 1) ∧
    (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
    (∀ i k, i ≠ k → ∀ v : Fin 4 → ℕ, (∑ j, v j) ≤ q i k + 1 →
        (∑ j, g i j * (v j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j : ℝ)) ≤ 0) ∧
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧
    (∀ i, (∑ j, if 0 < g i j then w j else 0) = N i) ∧
    count ![0,1,2] x ∧ count ![2,0,1] y ∧
    (∀ i, 3 * x i + y i ≤ 4 * N i) ∧
    ¬ ∃ d : Fin 3 → Fin 3 → ℕ,
      let X (i : Fin 3) := 1 + ∑ j, d i j
      (∀ i, d i i = 0) ∧ (∀ i, X i ≤ N i) ∧
      ∀ i j, i ≠ j → q i j ≤ d i j / (X j - d j i) + d j i / (X i - d i j) := by
  sorry

public theorem threshold_prefix {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : I → I → ℕ) (r : I → ℕ) (g : I → J → ℝ)
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ V : Finset J, V.card ≤ q i k + 1 →
       (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    let P := fun i => univ.filter fun w => 0 < g i w
    let loss := fun i k => if i = k then 0 else -(∑ w ∈ P k, g i w)
    let D := fun i (S : Finset I) => (r i : ℝ) + ∑ k ∈ S, loss i k
    ∃ F : I → Finset I → ℕ,
      (∀ i S, (∃ u ⊆ P i, u.card = F i S ∧ D i S < ∑ w ∈ u, g i w) ∧
        ∀ v ⊆ P i, v.card < F i S → ∑ w ∈ v, g i w ≤ D i S) ∧
      (∀ i S, 1 + r i ≤ F i S) ∧
      (∀ i, Monotone (F i)) ∧ (∑ i, F i univ) ≤ Fintype.card J ∧
      (∑ i, (P i).card) ≤ Fintype.card J ∧
      (∀ i, F i univ ≤ (P i).card) ∧
      ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
        q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S := by
  sorry

public theorem cut_clip {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (q : I → I → ℕ) (g : I → J → ℝ) (D : I → ℝ) (h : I → ℕ)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    (pos : ∀ i, 0 < h i)
    (small : ∀ i, ∀ V : Finset J, V.card < h i → ∑ j ∈ V, g i j ≤ D i)
    (U : I → Finset J) (hits : ∀ i, ∀ j ∈ U i, 0 < g i j)
    (large : ∀ i, D i + (∑ k ∈ univ.erase i, -(∑ j ∈ U k, g i j)) < ∑ j ∈ U i, g i j) :
    let W := univ.biUnion U
    ∃ c : I → ℝ, (∀ i, 0 < c i) ∧
      let z (i : I) (j : J) := min 1 (g i j / c i)
      (∀ i j, z i j ≤ 1) ∧ (∀ i k j, 0 < z i j → 0 < z k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, z i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, z k j * (w j : ℝ)) ≤ 0) ∧
      (∀ i, W.filter (fun j => 0 < z i j) = U i) ∧
      ∀ i, (h i:ℝ) - 1 < ∑ j ∈ W, z i j := by
  sorry

public theorem leaf_increment {A B K L q d N : ℕ} (ha : 0 < A) (hq : 0 < q)
    (db : d ≤ B) (cap : B + L ≤ N) (floors : q ≤ K / B + L / A) :
    (q:ℝ) * d * max 0 (1 - (((N:ℝ) - d) / q) / A) ≤ K := by
  sorry

public theorem star_win {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : Option I → Option I → ℕ) (r : Option I → ℕ) (g : Option I → J → ℝ)
    (positive : ∀ i, 0 < q none (some i))
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ V : Finset J, V.card ≤ q i k + 1 →
       (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    let N (i : Option I) := (univ.filter fun w => 0 < g i w).card
    let b (i : Option I) := 1 + r i
    let c (i : I) := ((N (some i):ℝ) - b (some i)) / q none (some i)
    1 ≤ ∫ u in (0:ℝ)..(N none : ℝ),
      1 / ((b none + ∑ i ∈ univ.filter (fun i => c i < u), q none (some i) * b (some i) : ℕ) : ℝ) := by
  sorry

public theorem star_criterion {I : Type*} [Fintype I] [DecidableEq I]
    (b n : ℕ) (d q N : I → ℕ) (hb : 0 < b) (hq : ∀ i, 0 < q i) (hn : ∀ i, d i ≤ N i) :
    let w (i : I) := q i * d i
    let c (i : I) := ((N i:ℝ) - d i) / q i
    let X (B : Finset I) := ((b + ∑ i ∈ B, w i : ℕ) : ℝ)
    let Z (i : I) (B : Finset I) := (d i:ℝ) + q i * (if i ∈ B then 0 else X B)
    let mixture := ∃ p : Finset I → ℝ, (∀ B, 0 ≤ p B) ∧ (∑ B, p B) = 1 ∧
      (∑ B, p B * X B) ≤ n ∧ ∀ i, (∑ B, p B * Z i B) ≤ N i
    let priced := ∀ (k : ℕ) (a : I → ℕ), ∃ B : Finset I,
      k * X B + (∑ i, (a i:ℝ) * Z i B) ≤ k * (n:ℝ) + ∑ i, (a i:ℝ) * N i
    let criterion := 1 ≤ ∫ u in (0:ℝ)..(n:ℝ), 1 / X (univ.filter fun i => c i < u)
    (mixture ↔ priced) ∧ (priced ↔ criterion) := by
  sorry

public theorem residual_star {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (q : V → V → ℕ) (F : V → Finset V → ℕ)
    (positive : ∀ i S, 0 < F i S) (mono : ∀ i, Monotone (F i))
    (floors : ∀ i j, i ≠ j → ∀ S T : Finset V, j ∉ S → i ∉ T →
        q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (v : V) (leaf : I → V) (distinct : Function.Injective leaf) (ne : ∀ i, v ≠ leaf i)
    (hq : ∀ i, 0 < q v (leaf i)) (P : Finset V) (hv : v ∉ P) (hl : ∀ i, leaf i ∉ P) :
    let X (B : Finset I) := ((F v P + ∑ i ∈ B, q v (leaf i) * F (leaf i) P : ℕ) : ℝ)
    let Z (i : I) (B : Finset I) :=
      (F (leaf i) P:ℝ) + q v (leaf i) * (if i ∈ B then 0 else X B)
    ∃ p : Finset I → ℝ, (∀ B, 0 ≤ p B) ∧ (∑ B, p B) = 1 ∧
      (∑ B, p B * X B) ≤ F v (P ∪ univ.image leaf) ∧
      ∀ i, (∑ B, p B * Z i B) ≤ F (leaf i) (insert v P) := by
  sorry

public theorem response_box {I : Type*} [DecidableEq I]
    (q : I → I → ℕ) (F : I → Finset I → ℕ) (S : I → I → Finset I)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (out : ∀ i j, j ∉ S i j)
    (floors : ∀ i j, i ≠ j → ∀ U V : Finset I, j ∉ U → i ∉ V →
      q i j ≤ (F i (insert j U) - F i U) / F j V + (F j (insert i V) - F j V) / F i U) :
    ∃ p : I → I → ℝ, (∀ i j, 0 ≤ p i j) ∧ (∀ i j, p i j + p j i = 1) ∧
      ∀ i j, q i j * p i j ≤
        (((F j (insert i (S j i)) - F j (S j i)) / F i (S i j) : ℕ) : ℝ) := by
  sorry

public theorem fixed_credit {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
    (q : I → I → ℕ) (F : I → Finset I → ℕ)
    (positive : ∀ i U, 0 < F i U) (mono : ∀ i, Monotone (F i))
    (p : I → I → ℝ) (opposite : ∀ i j, p i j + p j i = 1)
    (m : Z → ℝ) (r : Z → I → I → ℕ) (d : Z → I → I → ℝ)
    (nm : ∀ z, 0 ≤ m z) (mass : ∑ z, m z = 1)
    (inj : ∀ z i, Function.Injective (r z i))
    (compat : ∀ z i j k, r z i j < r z i k → p k i ≤ p j i)
    (fixed : ∀ i j, ∑ z, m z * d z i j = p i j) :
    let S := fun z i j => univ.filter fun k => r z i k < r z i j
    let H := fun i j => univ.filter fun k => 1 - p i j < p k i
    let A := fun i j => F i (H i j)
    (∀ z i j, (q i j:ℝ) * d z i j ≤
      (((F j (insert i (S z j i)) - F j (S z j i)) / F i (S z i j) : ℕ) : ℝ)) →
    ((∀ i j, (F i ∅:ℝ) + (∑ k, if 1 - p i j < p k i
      then (q k i:ℝ) * (p k i * A k i) else 0) ≤ A i j) ∧
     (∀ i, (F i ∅:ℝ) + (∑ k, (q k i:ℝ) * (p k i * A k i)) ≤ F i univ) ∧
     (∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j)) := by
  sorry

public theorem nested_order {I : Type*} [Fintype I]
    (q A : I → I → ℕ) (p : I → I → ℝ) (u : I → ℝ)
    (R : I → I → Prop) (positive : ∀ i j, 0 < A i j)
    (opposite : ∀ i j, p i j + p j i = 1)
    (growth : ∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j)
    (nu : ∀ i, 0 ≤ u i)
    (nested : ∀ i j, R i j → 0 < q i j ∧ u j < p i j ∧ p j i ≤ u i) :
    ∃ r : I → ℕ, Function.Injective r ∧ ∀ i j, R i j → r i < r j := by
  sorry

public theorem exists_credit {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → I → ℕ) (F : I → Finset I → ℕ)
    (positive : ∀ i U, 0 < F i U) (mono : ∀ i, Monotone (F i))
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (floors : ∀ i j, i ≠ j → ∀ U V : Finset I, j ∉ U → i ∉ V →
      q i j ≤ (F i (insert j U) - F i U) / F j V + (F j (insert i V) - F j V) / F i U) :
    ∃ p : I → I → ℝ, (∀ i j, 0 ≤ p i j) ∧ (∀ i j, p i j + p j i = 1) ∧
    let H := fun i j => univ.filter fun k => 1 - p i j < p k i
    let A := fun i j => F i (H i j)
    ((∀ i j, (F i ∅:ℝ) + (∑ k, if 1 - p i j < p k i
      then (q k i:ℝ) * (p k i * A k i) else 0) ≤ A i j) ∧
     (∀ i, (F i ∅:ℝ) + (∑ k, (q k i:ℝ) * (p k i * A k i)) ≤ F i univ) ∧
     (∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j)) := by
  sorry

public theorem tree_product {I S E : Type*} [Fintype I] [Fintype S] [Fintype E]
    [DecidableEq I] [DecidableEq E]
    (l r : E → I) (m : I → S → ℝ) (w : E → S → S → ℝ)
    (c : E → I → Bool) (cl : ∀ e, c e (l e) = true)
    (cr : ∀ e, c e (r e) = false)
    (sep : ∀ e f, f ≠ e → c e (l f) = c e (r f))
    (hm : ∀ i, ∑ s, m i s = 1)
    (left : ∀ e a, ∑ b, m (r e) b * w e a b = 1)
    (right : ∀ e b, ∑ a, m (l e) a * w e a b = 1) :
    let P := fun u : I → S => (∏ i, m i (u i)) * ∏ e, w e (u (l e)) (u (r e))
    (∑ u, P u) = 1 ∧ (∀ i (f : S → ℝ), ∑ u, P u * f (u i) = ∑ a, m i a * f a) ∧
    ∀ e : E, ∃ Q : (I → S) → ℝ,
      (∀ u, P u = Q u * w e (u (l e)) (u (r e))) ∧
      (∀ i (f : S → ℝ), ∑ u, Q u * f (u i) = ∑ a, m i a * f a) ∧
      ∀ d : I → Bool, (∀ f, f ≠ e → d (l f) = d (r f)) →
        ∀ F : (I → S) → ℝ, ∑ u, Q u * F u =
          ∑ u, ∑ v, Q u * Q v * F (fun i => if d i then u i else v i) := by
  sorry

public theorem tree_law {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (q : I → I → ℕ) (p : I → I → ℝ) (m u : I → S → ℝ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (forest : ∀ k i, 0 < q k i → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i)
    (hp : ∀ k i, 0 ≤ p k i) (opp : ∀ k i, p k i + p i k = 1)
    (nm : ∀ i s, 0 ≤ m i s) (hm : ∀ i, ∑ s, m i s = 1)
    (hu : ∀ i s, 0 ≤ u i s ∧ u i s < 1)
    (avg : ∀ k i, ∑ s, m i s * (if u i s < p k i then 1 else 0) = p k i) :
    ∃ P : (I → S) → ℝ, (∀ a, 0 ≤ P a) ∧ (∑ a, P a) = 1 ∧
      (∀ i (f : S → ℝ), ∑ a, P a * f (a i) = ∑ s, m i s * f s) ∧
      ∀ k i, 0 < q k i →
        (∀ a, P a ≠ 0 → (u i (a i) < p k i ↔ ¬u k (a k) < p i k)) ∧
        ∃ c : I → Bool, c k = true ∧ c i = false ∧
        (∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i) ∧
        ∀ X : (I → S) → ℝ,
          (∀ a v : I → S, ¬u k (a k) < p i k → X (fun j => if c j then a j else v j) = X a) →
          ∀ f : S → ℝ, (∑ a, P a * (f (a i) * ((if u i (a i) < p k i then 1 else 0) * X a))) =
          (∑ s, m i s * ((if u i s < p k i then 1 else 0) * f s)) / p k i *
          ∑ a, P a * ((if u i (a i) < p k i then 1 else 0) * X a) := by
  sorry

public theorem threshold_law {I : Type*} [Fintype I] (p : I → I → ℝ)
    (hp : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 1) :
    ∃ n : ℕ, ∃ m u : I → Fin n → ℝ, (∀ i s, 0 < m i s) ∧ (∀ i, ∑ s, m i s = 1) ∧
      (∀ i s, 0 ≤ u i s ∧ u i s < 1) ∧
      (∀ k i, ∑ s, m i s * (if u i s < p k i then 1 else 0) = p k i) ∧
      (∀ k i j, ∑ s, m i s * (if u i s < p k i then 1 else 0) *
        (if u i s < p j i then 0 else 1) = max 0 (p k i - p j i)) := by
  sorry

public theorem nested_costs {I Ω : Type*} [Fintype I] [Fintype Ω]
    (q : I → I → ℕ) (b t : I → ℝ) (A : I → I → ℝ)
    (m : Ω → ℝ) (e : Ω → I → I → ℝ) (x : Ω → I → ℝ)
    (hb : ∀ i, 0 < b i) (hA : ∀ i j, 0 < A i j)
    (nm : ∀ a, 0 ≤ m a) (mass : ∑ a, m a = 1)
    (he : ∀ a i j, 0 ≤ e a i j ∧ e a i j ≤ 1)
    (nx : ∀ a i, 0 ≤ x a i)
    (law : ∀ a i, m a ≠ 0 → x a i = b i + ∑ k, (q k i : ℝ) * (e a k i * x a k)) :
    let p := fun i j => ∑ a, m a * e a i j
    let u := fun i j => ∑ a, m a * (e a i j * x a i)
    (∀ k i j, 0 < q k i → ∑ a, m a * (e a i j * (e a k i * x a k)) =
      max 0 (p k i + p i j - 1) / p k i * u k i) →
    (∀ i j, 0 < p i j → b i +
      (∑ k, if 1 - p i j < p k i then (q k i : ℝ) * (p k i * A k i) else 0) ≤ A i j) →
    (∀ i, b i + ∑ k, (q k i : ℝ) * (p k i * A k i) ≤ t i) →
    (∀ i j, u i j ≤ p i j * A i j) ∧ (∀ i, ∑ a, m a * x a i ≤ t i) := by
  sorry

public theorem forest_budget {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → I → ℕ) (b : I → ℕ) (F : I → Finset I → ℕ)
    (hb : ∀ i, 0 < b i) (base : ∀ i, b i ≤ F i ∅)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (forest : ∀ k i, 0 < q k i → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i)
    (mono : ∀ i, Monotone (F i))
    (floors : ∀ i j, i ≠ j → ∀ U V : Finset I, j ∉ U → i ∉ V →
      q i j ≤ (F i (insert j U) - F i U) / F j V + (F j (insert i V) - F j V) / F i U) :
    ∃ n : ℕ, ∃ P : (I → Fin n) → ℝ, ∃ r x : (I → Fin n) → I → ℕ,
      (∀ a, 0 ≤ P a) ∧ (∑ a, P a = 1) ∧ (∀ a, Function.Injective (r a)) ∧
      (∀ a, P a ≠ 0 → ∀ i, x a i =
        b i + ∑ k, if r a k < r a i then q k i * x a k else 0) ∧
      ∀ i, ∑ a, P a * x a i ≤ F i univ := by
  sorry

public theorem forest_win {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : I → I → ℕ) (r : I → ℕ) (g : I → J → ℝ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (forest : ∀ k i, 0 < q k i → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i)
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ V : Finset J, V.card ≤ q i k + 1 →
       (∑ w ∈ V, g i w) ≤ 0 ∨ (∑ w ∈ V, g k w) ≤ 0)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    let V := fun i => univ.filter fun w => 0 < g i w
    let B := fun i => univ.filter fun k => 0 < q i k
    let D := fun i => (r i : ℝ) + ∑ k ∈ B i, -(∑ w ∈ V k, g i w)
    ∃ M : I → ℕ, ∃ n : ℕ, ∃ P : (I → Fin n) → ℝ, ∃ f x : (I → Fin n) → I → ℕ,
      (∀ i, (∃ U ⊆ V i, U.card = M i ∧ D i < ∑ w ∈ U, g i w) ∧
         ∀ U ⊆ V i, U.card < M i → ∑ w ∈ U, g i w ≤ D i) ∧
      (∀ a, 0 ≤ P a) ∧ (∑ a, P a = 1) ∧ (∀ a, Function.Injective (f a)) ∧
      (∀ a, P a ≠ 0 → ∀ i, x a i =
        (1 + r i) + ∑ k, if f a k < f a i then q k i * x a k else 0) ∧
      (∀ i, (∑ a, P a * x a i) ≤ M i ∧ M i ≤ (V i).card) ∧
      ∀ c : I → ℕ, ∃ a, P a ≠ 0 ∧ (∑ i, c i * x a i) ≤ ∑ i, c i * (V i).card := by
  sorry

public theorem two_stars {I J V : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq V]
    (q : V → V → ℕ) (F : V → Finset V → ℕ)
    (positive : ∀ i S, 0 < F i S) (mono : ∀ i, Monotone (F i))
    (floors : ∀ i j, i ≠ j → ∀ S T : Finset V, j ∉ S → i ∉ T →
        q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (left : Option I → V) (right : Option J → V)
    (linj : Function.Injective left) (rinj : Function.Injective right)
    (lp : ∀ i, 0 < q (left none) (left (some i)))
    (rp : ∀ j, 0 < q (right none) (right (some j)))
    (P S T : Finset V) (ps : P ⊆ S) (st : S ⊆ T)
    (lo : ∀ i, left i ∉ P) (li : ∀ i, left i ∈ S)
    (ro : ∀ j, right j ∉ S) (ri : ∀ j, right j ∈ T)
    (l : ℝ) (nl : 0 ≤ l)
    (test : ∀ j, (F (right j) P : ℝ) + (∑ i, (q (right j) (left i) : ℝ) * F (left i) S)
      ≤ l * F (right j) S) :
    let X (B : Finset I) := (F (left none) P : ℝ) +
      ∑ i ∈ B, (q (left none) (left (some i)) : ℝ) * F (left (some i)) P
    let A (B : Finset I) (i : Option I) := i.elim (X B) (fun k =>
      (F (left (some k)) P : ℝ) + q (left none) (left (some k)) * (if k ∈ B then 0 else X B))
    let d (B : Finset I) (j : Option J) := (F (right j) P : ℝ) +
      ∑ i, (q (right j) (left i) : ℝ) * A B i
    let Y (B : Finset I) (C : Finset J) := d B none +
      ∑ j ∈ C, (q (right none) (right (some j)) : ℝ) * d B (some j)
    let Z (B : Finset I) (C : Finset J) (j : Option J) := j.elim (Y B C) (fun k =>
      d B (some k) + q (right none) (right (some k)) * (if k ∈ C then 0 else Y B C))
    ∃ (p : Finset I → ℝ) (s : Finset J → ℝ),
      (∀ B, 0 ≤ p B) ∧ (∑ B, p B) = 1 ∧ (∀ C, 0 ≤ s C) ∧ (∑ C, s C) = 1 ∧
      (∀ i, (∑ B, p B * A B i) ≤ F (left i) S) ∧
      (∀ j, (∑ C, s C * ∑ B, p B * Z B C j) ≤ l * F (right j) T) := by
  sorry

public theorem cut_order {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    (p : A → ℝ) (s : B → ℝ) (one : ∑ a, p a = 1) (ns : ∀ b, 0 ≤ s b)
    (X : A → I → ℝ) (Y : B → J → ℝ) (M : I → ℝ) (N : J → ℝ)
    (left : ∀ i, (∑ a, p a * X a i) ≤ M i) (right : ∀ j, (∑ b, s b * Y b j) ≤ N j)
    (f : B → J → ℕ) (q : J → J → ℕ) (r : J → I → ℕ) (D H : J → ℝ)
    (law : ∀ b j, Y b j = H j + ∑ k, if f b k < f b j then (q j k:ℝ) * Y b k else 0)
    (l : ℝ) (nl : 0 ≤ l)
    (test : ∀ j, D j + (∑ i, (r j i:ℝ) * M i) ≤ l * H j) :
    ∃ Z : A → B → J → ℝ,
      (∀ a b j, Z a b j = D j + (∑ i, (r j i:ℝ) * X a i) +
         ∑ k, if f b k < f b j then (q j k:ℝ) * Z a b k else 0) ∧
      ∀ j, (∑ b, s b * ∑ a, p a * Z a b j) ≤ l * N j := by
  sorry

public theorem cut_separator {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]
    (X : I → J → ℝ) (t : J → ℝ) (nx : ∀ a j, 0 ≤ X a j) (nt : ∀ j, 0 ≤ t j)
    (fails : ¬ ∃ p : I → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
      ∀ j, (∑ a, p a * X a j) ≤ t j) :
    ∃ c : J → ℕ, (∀ a, ∑ j, (c j:ℝ) * t j < ∑ j, (c j:ℝ) * X a j) ∧
      ∀ S : Finset J, ∀ H : J → ℝ, ∀ l : ℝ, ∀ p : I → ℝ,
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      (∀ j ∈ S, (∑ a, p a * X a j) ≤ H j) →
      (∀ j ∉ S, (∑ a, p a * X a j) ≤ l * t j) →
      (∑ j ∈ S, (c j:ℝ) * (t j - H j)) < (l-1) * ∑ j ∈ Sᶜ, (c j:ℝ) * t j := by
  sorry

public theorem least_prefix {J : Type*} [Fintype J] [DecidableEq J]
    (h t : J → ℕ) (G : J → ℕ → ℝ) (loss : J → (J → ℕ) → ℝ)
    (mono : ∀ j, Monotone (loss j)) (start : h ≤ t) :
    let bad (u : J → ℕ) (j : J) := G j (u j) - G j (h j - 1) ≤ loss j u
    let ok (u : J → ℕ) := h ≤ u ∧ u ≤ t ∧ ∀ j, ¬ bad u j
    let step (u v : J → ℕ) :=
      ∃ j, bad u j ∧ u j < t j ∧ v = Function.update u j (u j + 1)
    let seen := Relation.ReflTransGen step h
    let done (u : J → ℕ) := ∀ v, ¬ step u v
    (∀ u v, step u v → (∑ j, (t j - v j)) < ∑ j, (t j - u j)) ∧
      (∃ u, seen u ∧ done u) ∧
      (∀ u, seen u → done u → (ok u ∧ ∀ v, ok v → u ≤ v) ∨ ¬∃ v, ok v) := by
  sorry

public theorem forest_cut {I J V : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq V] [Fintype V]
    (q : V → V → ℕ) (b : V → ℕ) (F : V → Finset V → ℕ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (pos : ∀ i, 0 < b i) (base : ∀ i, b i ≤ F i ∅)
    (mono : ∀ i, Monotone (F i))
    (floors : ∀ i j, i ≠ j → ∀ S T : Finset V, j ∉ S → i ∉ T →
        q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (left : I → V) (right : J → V)
    (linj : Function.Injective left) (rinj : Function.Injective right)
    (S : Finset V) (inside : ∀ i, left i ∈ S) (outside : ∀ j, right j ∉ S)
    (first : ∀ k i, 0 < q (left k) (left i) → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a d, 0 < q (left a) (left d) → c a = true → c d = false → a = k ∧ d = i)
    (last : ∀ k i, 0 < q (right k) (right i) → ∃ c : J → Bool, c k = true ∧ c i = false ∧
      ∀ a d, 0 < q (right a) (right d) → c a = true → c d = false → a = k ∧ d = i)
    (l : ℝ) (nl : 0 ≤ l)
    (test : ∀ j, (b (right j) : ℝ) + (∑ i, (q (right j) (left i) : ℝ) * F (left i) S)
      ≤ l * F (right j) S) :
    ∃ n m : ℕ, ∃ (p : (I → Fin n) → ℝ) (s : (J → Fin m) → ℝ),
    ∃ (r : (I → Fin n) → I → ℕ) (f : (J → Fin m) → J → ℕ),
    ∃ (X : (I → Fin n) → I → ℕ) (Z : (I → Fin n) → (J → Fin m) → J → ℕ),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ d, 0 ≤ s d) ∧ (∑ d, s d) = 1 ∧
      (∀ a, Function.Injective (r a)) ∧ (∀ d, Function.Injective (f d)) ∧
      (∀ a i, X a i = b (left i) +
        ∑ k, if r a k < r a i then q (left i) (left k) * X a k else 0) ∧
      (∀ a d j, Z a d j = b (right j) + (∑ i, q (right j) (left i) * X a i) +
        ∑ k, if f d k < f d j then q (right j) (right k) * Z a d k else 0) ∧
      (∀ i, (∑ a, p a * X a i) ≤ F (left i) S) ∧
      ∀ j, (∑ d, s d * ∑ a, p a * Z a d j) ≤ l * F (right j) univ := by
  sorry

public theorem triangle_thirteen :
    let g : Fin 3 → Fin 3 → ℝ := ![![1,0,0],![-2,1,0],![-2,-2,1]]
    let w : Fin 3 → ℕ := ![1,3,9]
    (∀ i j, g i j ≤ 1) ∧
    (∀ i k, i ≠ k → ∀ v : Fin 3 → ℕ, (∑ j, v j) ≤ 3 →
        (∑ j, g i j * (v j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j : ℝ)) ≤ 0) ∧
    (∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
    (∑ j, w j) = 13 ∧
    ∀ f x : Fin 3 → ℕ, Function.Injective f →
      (∀ i, x i = 1 + ∑ j, if f j < f i then 2 * x j else 0) → ∑ i, x i = 13 := by
  sorry

public theorem common_threshold :
    let R := Set.Ioo (0:ℝ) (3/4)
    let L := Set.Ioo (1/4:ℝ) 1
    let prob := fun s : Set ℝ => (MeasureTheory.volume s).toReal
    prob R = 3/4 ∧ prob L = 3/4 ∧
    R ∩ L ∩ R = Set.Ioo (1/4:ℝ) (3/4) ∧
    prob (R ∩ L ∩ R) = 1/2 ∧ prob R * prob L * prob R < prob (R ∩ L ∩ R) := by
  sorry

public theorem halfspace_bound {I W V : Type*} [Fintype I] [Fintype W] [Nonempty W]
    [AddCommGroup V] [Module ℝ V]
    (h : ℕ) (hh : 2 ≤ h) (v : W → V) (φ : I → V →ₗ[ℝ] ℝ) (c : I → ℝ)
    (small : Fintype.card W < ∑ k ∈ range (Fintype.card I), h^k) :
    let center := fun U : Finset W => (U.card:ℝ)⁻¹ • ∑ w ∈ U, v w
    (∀ i, c i < φ i (center univ)) →
    ∃ U : Finset W, U.Nonempty ∧ U.card ≤ h ∧
      ∃ i j, i ≠ j ∧ c i < φ i (center U) ∧ c j < φ j (center U) := by
  sorry

public theorem halfspace_sharp {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (h : ℕ) (hh : 2 ≤ h) :
    ∃ w : I → ℕ, ∃ g : I → (Σ i, Fin (w i)) → ℝ,
    let center := fun U : Finset (Σ i, Fin (w i)) => fun j =>
      if j ∈ U then (U.card:ℝ)⁻¹ else 0
    Fintype.card (Σ i, Fin (w i)) = (∑ k ∈ range (Fintype.card I), h^k) ∧
    (∀ i, 0 < ∑ j, g i j * center univ j) ∧
    ∀ U : Finset (Σ i, Fin (w i)), U.Nonempty → U.card ≤ h →
      ∀ i l, i ≠ l → (∑ j, g i j * center U j) ≤ 0 ∨ (∑ j, g l j * center U j) ≤ 0 := by
  sorry

public theorem sun_gap {J : Type*} [Fintype J] :
    let q : Fin 6 → Fin 6 → ℕ :=
      ![![0,0,2,2,0,0],![0,0,2,0,2,0],![2,2,0,2,2,0],
        ![2,0,2,0,2,2],![0,2,2,2,0,2],![0,0,0,2,2,0]]
    let d : Fin 6 → Fin 6 → ℕ :=
      ![![0,0,2,8,0,0],![0,0,2,0,0,0],![0,0,0,0,0,0],
        ![0,0,2,0,0,1],![0,6,2,8,0,4],![0,0,0,1,0,0]]
    let f : Fin 6 → ℕ := ![0,2,4,3,1,5]
    let X : Fin 6 → ℕ := ![11,3,1,4,21,2]
    let y : Fin 6 → ℕ := ![1,3,21,5,1,13]
    let g : Fin 6 → Fin 6 → ℝ := fun i j =>
      (if i = j then 1 else 0) - (if f j < f i then (q i j:ℝ) else (0:ℝ))
    (∀ i, X i = 1 + ∑ j, d i j) ∧ (∑ i, X i) = 42 ∧
    (∀ i j, 0 < q i j → X i ≤ X j →
      X i ≤ d i j + d j i ∧ q i j * X i ≤ (q i j + 1) * d i j + d j i) ∧
    Function.Injective f ∧ (∀ i, y i = 1 + ∑ j, if f j < f i then q i j * y j else 0) ∧
    (∑ i, y i) = 44 ∧
    (∀ i j, g i j ≤ 1) ∧ (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
    (∀ i k, i ≠ k → ∀ w : Fin 6 → ℕ, (∑ j, w j) ≤ q i k + 1 →
      (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0) ∧
    (∀ i, ∑ j, g i j * (y j:ℝ) = 1) ∧
    (∀ t : Fin 6 → J → ℝ, (∀ i j, t i j ≤ 1) →
      (∀ i k j, 0 < t i j → 0 < t k j → i = k) →
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, t i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, t k j * (w j:ℝ)) ≤ 0) →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, t i j * (w j:ℝ)) → 44 ≤ ∑ j, w j) := by
  sorry

public theorem bipartite_threshold {I : Type*} [Fintype I] [DecidableEq I]
    (q A : I → I → ℕ) (p : I → I → ℝ)
    (symm : ∀ i j, q i j = q j i)
    (positive : ∀ i j, 0 < A i j)
    (hp : ∀ i j, 0 ≤ p i j) (opp : ∀ i j, p i j + p j i = 1)
    (growth : ∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j)
    (c : I → Bool) (bip : ∀ i j, 0 < q i j → c i ≠ c j) :
    ∃ n : ℕ, ∃ m u : Fin n → ℝ, ∃ r : Fin n → I → ℕ,
      (∀ s, 0 < m s) ∧ (∑ s, m s = 1) ∧ (∀ s, 0 ≤ u s ∧ u s < 1) ∧
      (∀ s, Function.Injective (r s)) ∧
      (∀ s i j, 0 < q i j → (r s i < r s j ↔ if c j then u s < p i j else p j i ≤ u s)) ∧
      (∀ i j, 0 < q i j → (∑ s, m s * (if r s i < r s j then 1 else 0)) = p i j) := by
  sorry

public theorem bipartite_exact {I J : Type*} [Fintype I] [Fintype J]
    (q : I → I → ℕ) (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0) :
    let B := 2 * Fintype.card I + ∑ i, ∑ j, q i j
    let bip := ∃ c : I → Bool, ∀ i j, c i = c j → q i j = 0
    (∀ g : I → J → ℝ, (∀ i j, g i j ≤ 1) →
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) →
      (∀ i k, i ≠ k → ∀ v : J → ℕ, (∑ j, v j) ≤ q i k + 1 →
        (∑ j, g i j * (v j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℝ)) ≤ 0) →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j:ℝ)) →
        B ≤ 2 * ∑ j, w j ∧ (B = 2 * ∑ j, w j → bip)) ∧
    (bip → ∃ g : I → I → ℝ, ∃ w : I → ℕ, (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ v : I → ℕ, (∑ j, v j) ≤ q i k + 1 →
        (∑ j, g i j * (v j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℝ)) ≤ 0) ∧
      (∀ i, ∑ j, g i j * (w j:ℝ) = 1) ∧ 2 * (∑ j, w j) = B) := by
  sorry

end Graviterra.Delay

@[expose] public section
noncomputable section
namespace Replication.Shape
/-- Prices are positive and both singleton probes are available. -/
structure Budget where
  u : ℕ
  v : ℕ
  n : ℕ
  hu : 0 < u
  hv : 0 < v
  fu : u ≤ n
  fv : v ≤ n

/-- Adjacent rays at the given budget. -/
structure Cell (t : Budget) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  ha : 0 < a
  hd : 0 < d
  det : a * d = b * c + 1
  left : t.u * a + t.v * b ≤ t.n
  right : t.u * c + t.v * d ≤ t.n
  outside : t.n < (t.u * a + t.v * b) + (t.u * c + t.v * d)

end Replication.Shape

namespace Replication.GraphMargin
open Finset
universe u v
section
variable {I : Type*} [Fintype I]

structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

end
section
variable {I J : Type*} [Fintype I] [Fintype J]
structure Legal (G : Graph I) (g : I → J → ℝ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0

end
section
variable {I : Type u} [Fintype I]
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i
end
section
variable {I : Type*} [Fintype I]
def loaded (G : Graph I) (r : I → ℕ) (f : I → ℕ) (i : I) : ℕ :=
  (1 + r i) + ∑ j, if _h : f j < f i then G.q i j * loaded G r f j else 0
termination_by f i

end
def OrderLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧ (∑ i, paths G f i) ≤ ∑ j, w j

def budget (q : ℕ) : Shape.Budget := ⟨1,1,q+1,one_pos,one_pos,Nat.le_add_left 1 q,Nat.le_add_left 1 q⟩
def Pattern (q : ℕ) (l k : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c

variable {I : Type*} [Fintype I]
def Form (G : Graph I) (L : I → I → ℝ) : Prop :=
  (∀ i, L i i = 0) ∧ ∀ i j, Pattern (G.q i j) (L i j) (L j i)

def Mixed (L : I → I → ℝ) (i j : I) := 0 < L i j ∧ 0 < L j i
end Replication.GraphMargin

namespace Graviterra.Delay.Prefix
open Replication Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]

def Law (G : Graph I) (r : I → ℕ) (t : I → ℝ) : Prop :=
  ∃ (A : Type u) (_fa : Fintype A) (p : A → ℝ) (f : A → I → ℕ),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ a, Function.Injective (f a)) ∧
    ∀ i, (∑ a, p a * loaded G r (f a) i) ≤ t i

def P (g : I → J → ℝ) (i : I) : Finset J := univ.filter fun j => 0 < g i j

def debit (g : I → J → ℝ) (i k : I) :=
  if i = k then (0:ℝ) else -(∑ j ∈ P g k, g i j)

def D (g : I → J → ℝ) (r : I → ℕ) (i : I) (S : Finset I) :=
  (r i : ℝ) + ∑ k ∈ S, debit g i k

def Budget (g : I → J → ℝ) (r : I → ℕ) (S : Finset I) (t : I → ℕ) : Prop :=
  ∀ i, (∃ U ⊆ P g i, U.card = t i ∧ D g r i S < ∑ j ∈ U, g i j) ∧
    ∀ U ⊆ P g i, U.card < t i → ∑ j ∈ U, g i j ≤ D g r i S

def Assertion (G : Graph I) : Prop :=
  ∀ (J : Type v) [Fintype J] (g : I → J → ℝ) (r : I → ℕ), Legal G g →
    (∀ i, (r i:ℝ) < ∑ j, g i j) → ∀ t, Budget g r univ t →
    Law G r (fun i => t i)

def HitLaw (G : Graph I) : Prop :=
  ∀ (J : Type v) [Fintype J] (g : I → J → ℝ) (r : I → ℕ), Legal G g →
    ∀ W : Finset J, (∀ i, (r i:ℝ) < ∑ j ∈ W, g i j) →
    Law G r (fun i => ((W.filter fun j => 0 < g i j).card : ℝ))

def induced (G : Graph I) (S : Finset I) : Graph S where
  q i j := G.q i j
  symm _ _ := G.symm _ _
  diag _ := G.diag _

def onSet (S : Finset I) {α : Type*} (f : I → α) (i : S) := f i

def costs (G : Graph I) (r : I → ℕ) (S : Finset I) (M : I → ℝ) (j : I) : ℝ :=
  1 + (r j:ℝ) + ∑ i ∈ S, (G.q j i:ℝ) * M i

def capAt (S : Finset I) (M t : I → ℝ) (l : ℝ) (i : I) :=
  if i ∈ S then M i else l * t i

def Rounded (G : Graph I) (g : I → J → ℝ) (r t : I → ℕ) (S : Finset I) (M : I → ℝ) : Prop :=
  let h j := ⌈costs G r S M j⌉₊
  ∃ (U : ↥(Sᶜ) → Finset J) (a : ↥(Sᶜ) → ℝ),
    (∀ j, U j ⊆ P g j) ∧ (∀ j, (U j).card ≤ t j) ∧
    (∀ j : ↥(Sᶜ), ∀ V ⊆ P g j, V.card < h j → ∑ w ∈ V, g j w ≤ a j) ∧
    ∀ j, a j + (∑ k ∈ univ.erase j, -(∑ w ∈ U k, g j w)) < ∑ w ∈ U j, g j w

def Table (d : ℕ) (q : I → I → ℕ) (g : I → J → ℤ) (w : J → ℕ) (score : I → ℤ) : Prop :=
  ∃ G : Graph I, G.q = q ∧ Legal G (fun i j => (g i j:ℝ) / d) ∧
    ∀ i, 0 < score i ∧ ∑ j, (g i j:ℝ) / d * w j = (score i:ℝ) / d

def avail (g : I → J → ℤ) (w : J → ℕ) (i : I) (k : J) :=
  if 0 < g i k then w k else 0

def debt [DecidableEq I] (g : I → J → ℤ) (w : J → ℕ) (S : I → Bool) (i : I) :=
  ∑ j, if S j = true ∧ i ≠ j then -(∑ k, g i k * (avail g w j k:ℤ)) else 0

/-- A multiplicity-vector version of the minimum budget at zero threshold. -/
def Packed [DecidableEq I] (g : I → J → ℤ) (w : J → ℕ) (S : I → Bool) (H : I → ℕ) : Prop :=
  ∀ i, (∃ u : J → ℕ, u ≤ avail g w i ∧ (∑ j, u j) = H i ∧
        debt g w S i < ∑ j, g i j * (u j:ℤ)) ∧
    ∀ u : J → ℕ, u ≤ avail g w i → (∑ j, u j) < H i →
      (∑ j, g i j * (u j:ℤ)) ≤ debt g w S i

def charge (q : I → I → ℕ) (S : I → Bool) (H : I → ℕ) (i : I) :=
  1 + ∑ j, if S j then q i j * H j else 0

def counts (q : I → I → ℕ) (f x : I → ℕ) : Prop :=
  Function.Injective f ∧ ∀ i, x i = 1 + ∑ j, if f j < f i then q i j * x j else 0

def PairCoin (q : ℕ) (l k u v w z : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c ∧ 1 ≤ u*s.a ∧ 1 ≤ v*s.d ∧
    let p := (s.b:ℝ)+s.d-1
    let r := (s.c:ℝ)+s.a-1
    w = p/(p+r) ∧ z = r/(p+r)

def Coins (G : Graph I) (L : I → I → ℝ) (d : I → ℝ) (w : I → I → ℝ) : Prop :=
  ∀ i j, (Mixed L i j → PairCoin (G.q i j) (L i j) (L j i) (d i) (d j) (w i j) (w j i)) ∧
    (¬ Mixed L i j → w i j = if 0 < L i j then 1 else 0)

/-- For every oriented subset of the positive edges, the probability of
all comparisons in that subset factors into its one-edge probabilities.
An arc (u,v) means v precedes u. -/
def Independent (G : Graph I) (x : I → ℝ) (w : I → I → ℝ) : Prop :=
  ∃ (A : Type u) (_fa : Fintype A) (p : A → ℝ) (f : A → I → ℕ),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ a, Function.Injective (f a)) ∧
    (∀ i, (∑ a, p a * paths G (f a) i) ≤ x i) ∧
    ∀ D : Finset (I × I), (∀ e ∈ D, 0 < G.q e.1 e.2 ∧ e.swap ∉ D) →
      (∑ a, p a * ∏ e ∈ D, (if f a e.2 < f a e.1 then (1:ℝ) else 0)) =
        ∏ e ∈ D, w e.1 e.2

def Tops (g : I → J → ℝ) (F : I → ℕ → Finset J) : Prop :=
  ∀ i, Monotone (F i) ∧ ∀ n, F i n ⊆ P g i ∧ (F i n).card = min n (P g i).card ∧
    ∀ V ⊆ P g i, V.card ≤ n → ∑ j ∈ V, g i j ≤ ∑ j ∈ F i n, g i j

theorem budget_exists {G : Graph I} {g : I → J → ℝ} {r : I → ℕ} (leg : Legal G g)
    (wins : ∀ i, (r i:ℝ) < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ,
      (∀ S, Budget g r S (fun i => F i S)) ∧ (∀ i S, 1 + r i ≤ F i S) ∧
      (∀ i, Monotone (F i)) ∧ (∀ i, F i univ ≤ (P g i).card) := by
  sorry

theorem trim_hits {G : Graph I} {g : I → J → ℝ} {r : I → ℕ}
    {t : I → ℕ} (leg : Legal G g) (h : Budget g r univ t) :
    ∃ W : Finset J, (∀ i, (r i:ℝ) < ∑ j ∈ W, g i j) ∧
      ∀ i, (W.filter fun j => 0 < g i j).card = t i := by
  sorry

theorem assertion_iff (G : Graph I) : Assertion.{u,v} G ↔ HitLaw.{u,v} G := by
  sorry

theorem universal_iff :
    (∀ (V : Type u) [Fintype V] (G : Graph V), Assertion.{u,v} G) ↔
      OrderLower.{u,v} := by
  sorry

theorem assembled (G : Graph I) (r : I → ℕ) (S : Finset I) (M t : I → ℝ)
    (s : I → ℕ) (l : ℝ) (nl : 0 ≤ l)
    (left : Law (induced G S) (onSet S r) (onSet S M))
    (right : Law (induced G Sᶜ) (onSet Sᶜ s) (onSet Sᶜ t))
    (test : ∀ j ∉ S, costs G r S M j ≤ l * (1 + (s j:ℝ))) :
    Law G r (capAt S M t l) := by
  sorry

theorem cut_law {G : Graph I} {g : I → J → ℝ} {r H t : I → ℕ} {S : Finset I}
    (leg : Legal G g) (h : Budget g r S H) (full : Budget g r univ t)
    (left : Assertion.{u,v} (induced G S)) (right : Assertion.{u,v} (induced G Sᶜ))
    (l : ℝ) (nl : 0 ≤ l)
    (test : ∀ j ∉ S, costs G r S (fun i => H i) j ≤ l * H j) :
    Law G r (capAt S (fun i => H i) (fun i => t i) l) := by
  sorry

theorem Law.average {G : Graph I} {r : I → ℕ} {t : I → ℝ} (nonneg : ∀ i, 0 ≤ t i)
    (B : J → I → ℝ) (laws : ∀ j, Law G r (B j)) (p : J → ℝ)
    (np : ∀ j, 0 ≤ p j) (one : (∑ j, p j) = 1)
    (fit : ∀ i, (∑ j, p j * B j i) ≤ t i) : Law G r t := by
  sorry

theorem minimal_cuts {G : Graph I} {g : I → J → ℝ} {r t : I → ℕ}
    (leg : Legal G g) (win : ∀ i, (r i:ℝ) < ∑ j, g i j) (full : Budget g r univ t)
    (fail : ¬ Law G r (fun i => t i))
    (minimal : ∀ (V : Type u) [Fintype V] (K : Graph V),
      Fintype.card V < Fintype.card I → Assertion.{u,v} K) :
    ∃ c : I → ℕ,
      (∀ f : I → ℕ, Function.Injective f →
        (∑ i, (c i:ℝ) * t i) < ∑ i, (c i:ℝ) * loaded G r f i) ∧
      ∀ S : Finset I, S.Nonempty → Sᶜ.Nonempty →
      ∃ (H : I → ℕ) (j : I), j ∉ S ∧ Budget g r S H ∧
        let d := costs G r S (fun i => H i)
        let l := d j / H j
        (∀ k ∉ S, d k / H k ≤ l) ∧ 1 < l ∧
        (∑ i ∈ S, (c i:ℝ) * ((t i:ℝ) - H i)) < (l-1) * ∑ k ∈ Sᶜ, (c k:ℝ) * t k := by
  sorry

theorem rounded_test {G : Graph I} {g : I → J → ℝ} {r t : I → ℕ}
    {S : Finset I} {M : I → ℝ}
    (leg : Legal G g) (left : Law (induced G S) (onSet S r) (onSet S M))
    (fit : ∀ i ∈ S, M i ≤ t i) (right : Assertion.{u,v} (induced G Sᶜ))
    (check : Rounded G g r t S M) : Law G r (fun i => t i) := by
  sorry

theorem successful_cut_rounded {G : Graph I} {g : I → J → ℝ} {r H t : I → ℕ}
    {S : Finset I} {M : I → ℝ} (leg : Legal G g) (h : Budget g r S H)
    (full : Budget g r univ t) (test : ∀ j ∉ S, costs G r S M j ≤ H j) :
    Rounded G g r t S M := by
  sorry

omit [Fintype I] in
theorem prune {G : Graph I} {g : I → J → ℝ} (leg : Legal G g) :
    ∃ z : I → J → ℝ, Legal G z ∧ (∀ i j, g i j ≤ z i j) ∧
      (∀ i j, 0 < z i j ↔ 0 < g i j) ∧
      (∀ i j, 0 < g i j → z i j = g i j) ∧
      (∀ i k j, i ≠ k → 0 < g k j → G.q i k = 0 → z i j = 0) ∧
      (∀ i j, (∀ k, g k j ≤ 0) → z i j = 0) ∧
      ∀ i k j, 0 < g k j → 0 < G.q i k → z i j = g i j := by
  sorry

theorem mixed_edge :
    let q : Fin 2 → Fin 2 → ℕ := ![![0,3],![3,0]]
    let g : Fin 2 → Fin 2 → ℤ := ![![10,-5],![-12,10]]
    let w : Fin 2 → ℕ := ![2,3]
    let S : Fin 2 → Bool := ![true,false]
    let T : Fin 2 → Bool := ![false,true]
    let H : Fin 2 → ℕ := ![1,3]
    let K : Fin 2 → ℕ := ![2,1]
    let x : Fin 2 → ℕ := ![1,4]
    let y : Fin 2 → ℕ := ![4,1]
    Table 10 q g w ![5,6] ∧ Packed g w (fun _ => true) w ∧
    Packed g w S H ∧ Packed g w T K ∧
    charge q S H 1 = 4 ∧ H 1 = 3 ∧ charge q T K 0 = 4 ∧ K 0 = 2 ∧
    counts q ![0,1] x ∧ counts q ![1,0] y ∧
    ¬ x ≤ w ∧ ¬ y ≤ w ∧ ∀ i, 2 * x i + y i = 3 * w i := by
  sorry

theorem rounded_path :
    let q : Fin 3 → Fin 3 → ℕ := ![![0,1,0],![1,0,1],![0,1,0]]
    let g : Fin 3 → Fin 4 → ℤ := ![![20,-20,0,0],![-9,20,8,-22],![0,0,0,20]]
    let w : Fin 4 → ℕ := ![2,1,3,1]
    let S : Fin 3 → Bool := ![true,false,false]
    let T : Fin 3 → Bool := ![false,true,true]
    let H : Fin 3 → ℕ := ![1,1,1]
    let N : Fin 3 → ℕ := ![2,4,1]
    let a : Fin 3 → ℤ := ![0,20,0]
    Table 20 q g w ![20,4,20] ∧ Packed g w (fun _ => true) N ∧ Packed g w S H ∧
    charge q S H 1 = 2 ∧ H 1 < charge q S H 1 ∧ charge q S H 2 = 1 ∧
    (∀ i, T i = true →
      (∑ j, avail g w i j) = N i ∧
      (∀ u : Fin 4 → ℕ, u ≤ avail g w i → (∑ j, u j) < charge q S H i →
        (∑ j, g i j * (u j:ℤ)) ≤ a i) ∧
      a i + debt g w T i < ∑ j, g i j * (avail g w i j:ℤ)) ∧
    counts q ![0,2,1] ![1,3,1] ∧ ![1,3,1] ≤ N := by
  sorry

theorem cyclic :
    let q : Fin 4 → Fin 4 → ℕ := ![![0,4,1,1],![4,0,0,1],![1,0,0,1],![1,1,1,0]]
    let g : Fin 4 → Fin 5 → ℤ :=
      ![![352,22,-88,-22,-1],![-1056,0,352,0,-1],![-352,0,0,352,-1],![-352,-352,-352,-352,352]]
    let w : Fin 5 → ℕ := ![1,3,4,2,11]
    let S : Fin 4 → Bool := ![true,true,true,false]
    let H : Fin 4 → ℕ := ![4,4,2,11]
    let x : Fin 4 → ℕ := ![1,5,2,9]
    let y : Fin 4 → ℕ := ![6,1,1,9]
    Table 352 q g w ![11,341,341,352] ∧
    Packed g w S H ∧ Packed g w (fun _ => true) H ∧
    charge q S H 3 = H 3 ∧
    (0 < q 0 1 ∧ 0 < q 1 3 ∧ 0 < q 3 0) ∧
    (∀ i k, S i = true → S k = true → 0 < q i k → i = 0 ∨ k = 0) ∧
    (∀ i, i ≠ 3 → (∃ j, 0 < g i j ∧ g 3 j < 0) ∧ (∃ j, 0 < g 3 j ∧ g i j < 0)) ∧
    counts q ![0,1,2,3] x ∧ counts q ![2,0,1,3] y ∧
    (∀ i, 3 * x i + y i = ![9,16,7,36] i ∧ 3 * x i + y i ≤ 4 * H i) ∧
    ¬ ∃ d : Fin 4 → Fin 4 → ℕ,
      let X (i : Fin 4) := 1 + ∑ j, d i j
      (∀ i, d i i = 0) ∧ (∀ i, X i ≤ H i) ∧
      ∀ i j, i ≠ j → q i j ≤ d i j / (X j - d j i) + d j i / (X i - d i j) := by
  sorry

theorem independent_rounding (G : Graph I) (L : I → I → ℝ) (h : Form G L) :
    (∀ x : I → ℝ, 0 ≤ x → (∀ i, 1 + (∑ j, L i j * x j) ≤ x i) →
      ∃ w, Coins G L (fun _ => 1) w ∧ Independent G x w) ∧
    (∀ n : I → ℕ, (∀ i, (∑ j, L i j * (n j:ℝ)) < n i) →
      ∃ d w, Coins G L d w ∧ Independent G (fun i => n i) w) := by
  sorry

omit [Fintype I] in
theorem tops_exist (g : I → J → ℝ) : ∃ F, Tops g F := by
  sorry

theorem prefix_search {G : Graph I} {g : I → J → ℝ} {r t : I → ℕ}
    {S : Finset I} {M : I → ℝ}
    (leg : Legal G g) (left : Law (induced G S) (onSet S r) (onSet S M))
    (fit : ∀ i ∈ S, M i ≤ t i) (right : Assertion.{u,v} (induced G Sᶜ))
    (F : ↥(Sᶜ) → ℕ → Finset J) (top : Tops (onSet Sᶜ g) F) :
    let h (j : ↥(Sᶜ)) := ⌈costs G r S M j⌉₊
    let T := onSet Sᶜ t
    let gain (j : ↥(Sᶜ)) n := ∑ w ∈ F j n, g j w
    let loss (j : ↥(Sᶜ)) (u : ↥(Sᶜ) → ℕ) := ∑ k ∈ univ.erase j, -(∑ w ∈ F k (u k), g j w)
    let bad (u : ↥(Sᶜ) → ℕ) (j : ↥(Sᶜ)) := gain j (u j) - gain j (h j - 1) ≤ loss j u
    let ok (u : ↥(Sᶜ) → ℕ) := h ≤ u ∧ u ≤ T ∧ ∀ j, ¬ bad u j
    let step (u v : ↥(Sᶜ) → ℕ) :=
      ∃ j, bad u j ∧ u j < T j ∧ v = Function.update u j (u j + 1)
    let seen := Relation.ReflTransGen step h
    let done (u : ↥(Sᶜ) → ℕ) := ∀ v, ¬ step u v
    (∀ u, ok u → Law G r (fun i => t i)) ∧
      ((¬ h ≤ T ∧ ¬∃ v, ok v) ∨
       ((∀ u v, step u v → (∑ j, (T j - v j)) < ∑ j, (T j - u j)) ∧
        (∃ u, seen u ∧ done u) ∧
        (∀ u, seen u → done u → (ok u ∧ ∀ v, ok v → u ≤ v) ∨ ¬∃ v, ok v))) := by
  sorry

theorem full_prefix_passes {G : Graph I} {g : I → J → ℝ} {r H t : I → ℕ}
    {S : Finset I} {M : I → ℝ} (leg : Legal G g) (h : Budget g r S H)
    (full : Budget g r univ t) (test : ∀ j ∉ S, costs G r S M j ≤ H j)
    (F : ↥(Sᶜ) → ℕ → Finset J) (top : Tops (onSet Sᶜ g) F) :
    ∀ j : ↥(Sᶜ), let b := ⌈costs G r S M j⌉₊
      b ≤ t j ∧
      (∑ w ∈ F j (t j), g j w) - (∑ w ∈ F j (b - 1), g j w) >
        ∑ k ∈ univ.erase j, -(∑ w ∈ F k (t k), g j w) := by
  sorry

end Graviterra.Delay.Prefix

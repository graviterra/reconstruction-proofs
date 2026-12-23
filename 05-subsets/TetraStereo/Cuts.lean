module

public import TetraStereo.Star
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Independent cuts and a two-star order bound

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each block is a star rooted at none. An order within a star is specified
by the subset of leaves before its center. All vertices in the left
star precede all vertices in the right star. Edges across the cut have
arbitrary nonnegative integer weights. The cross-budget test is exactly
the one in the supplement on integer delay.
-/

noncomputable section
namespace Graviterra.Delay
open Finset
namespace Cut
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def eval (q : I → ℕ) (b : Option I → ℝ) (B : Finset I) (i : Option I) : ℝ :=
  let X := b none + ∑ j ∈ B, (q j:ℝ) * b (some j)
  i.elim X (fun j => b (some j) + q j * (if j ∈ B then 0 else X))

lemma application [Fintype I] (q : V → V → ℕ) (F : V → Finset V → ℕ)
    (positive : ∀ i S, 0 < F i S) (mono : ∀ i, Monotone (F i))
    (floors : ∀ i j, i ≠ j → ∀ S T : Finset V, j ∉ S → i ∉ T →
        q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (f : Option I → V) (inj : Function.Injective f)
    (hq : ∀ i, 0 < q (f none) (f (some i)))
    (P U : Finset V) (sub : P ⊆ U) (out : ∀ i, f i ∉ P) (inn : ∀ i, f i ∈ U) :
    ∃ p : Finset I → ℝ, (∀ B, 0 ≤ p B) ∧ (∑ B, p B) = 1 ∧
      ∀ i, (∑ B, p B * eval (fun j => q (f none) (f (some j)))
        (fun k => (F (f k) P : ℝ)) B i) ≤ F (f i) U := by
  let C := f none
  let L := fun i => f (some i)
  have li : Function.Injective L := fun _ _ h => Option.some.inj (inj h)
  have ne (i) : C ≠ L i := fun h => (show (none : Option I) ≠ some i by simp) (inj h)
  obtain ⟨p,hp,one,cost,leaf⟩ :=
    residual_star q F positive mono floors C L li ne hq P (out none) (fun i => out (some i))
  refine ⟨p,hp,one,?_⟩
  intro i
  cases i with
  | none =>
    have hsub : P ∪ univ.image L ⊆ U := by
      apply union_subset sub
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact inn (some j)
    apply le_trans _ (Nat.cast_le.mpr (mono C hsub))
    simpa [eval,C,L] using cost
  | some i =>
    apply le_trans _ (Nat.cast_le.mpr (mono (L i) (insert_subset (inn none) sub)))
    simpa [eval,C,L] using leaf i

omit [DecidableEq V] in
lemma mean {A : Type*} [Fintype A] (q : I → ℕ) (p : A → ℝ)
    (v : A → Option I → ℝ) (h : Option I → ℝ) (l : ℝ)
    (bound : ∀ i, (∑ a, p a * v a i) ≤ l * h i) (B : Finset I) (i : Option I) :
    (∑ a, p a * eval q (v a) B i) ≤ l * eval q h B i := by
  let X (v : Option I → ℝ) := v none + ∑ j ∈ B, (q j:ℝ)*v (some j)
  have central : (∑ a, p a * X (v a)) ≤ l * X h := by
    simp only [X,mul_add,sum_add_distrib,mul_sum]
    rw [sum_comm (s := (univ : Finset A))]
    apply add_le_add (bound none)
    apply sum_le_sum
    intro j _
    simpa only [mul_sum,mul_left_comm] using
      (mul_le_mul_of_nonneg_left (bound (some j)) (Nat.cast_nonneg (α := ℝ) (q j)))
  cases i with
  | none => exact central
  | some i =>
    by_cases hi : i ∈ B
    · simpa [eval,hi] using bound (some i)
    simp only [eval,Option.elim_some,ite_eq_right hi,mul_add,sum_add_distrib]
    refine add_le_add (bound (some i)) ?_
    have m := mul_le_mul_of_nonneg_left central (Nat.cast_nonneg (α := ℝ) (q i))
    simpa only [X,mul_sum,mul_left_comm,mul_add,sum_add_distrib] using m

end Cut

/-- A sufficient criterion for concatenating two star orders.
Here `left` and `right` name the vertices. The inputs to the second
block are its initial demands plus the full contributions from the
sampled first order. Setting `l = 1` gives the cut test. -/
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
  intro X A d Y Z
  obtain ⟨p,hp,one,first⟩ :=
    Cut.application q F positive mono floors left linj lp P S ps lo li
  obtain ⟨s,hs,full,last⟩ :=
    Cut.application q F positive mono floors right rinj rp S T st ro ri
  change ∀ i, (∑ B, p B * A B i) ≤ F (left i) S at first
  refine ⟨p,s,hp,one,hs,full,first,?_⟩
  have paid (j : Option J) : (∑ B, p B * d B j) ≤ l * (F (right j) S:ℝ) := by
    apply le_trans _ (test j)
    unfold d
    simp only [mul_add,sum_add_distrib,← sum_mul,one,one_mul,mul_sum]
    rw [sum_comm (s := (univ : Finset (Finset I)))]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    simpa only [mul_sum,mul_left_comm] using
      mul_le_mul_of_nonneg_left (first i) (Nat.cast_nonneg (α := ℝ) (q (right j) (left i)))
  intro j
  apply le_trans _ (mul_le_mul_of_nonneg_left (last j) nl)
  rw [mul_sum]
  apply sum_le_sum
  intro C _
  rw [mul_left_comm l]
  exact mul_le_mul_of_nonneg_left (Cut.mean (fun i => q (right none) (right (some i))) p
    d (fun k => (F (right k) S:ℝ)) l paid C j) (hs C)

#print axioms two_stars
namespace Cut

variable {J : Type*} [Fintype J]

def step (f : J → ℕ) (q : J → J → ℕ) (b : J → ℝ) : ℕ → J → ℝ
  | 0 => b
  | n+1 => fun j => b j + ∑ k, if f k < f j then (q j k:ℝ) * step f q b n k else 0

lemma stable (f : J → ℕ) (q : J → J → ℕ) (b : J → ℝ) {n m : ℕ} {j : J}
    (hn : f j < n) (hm : f j < m) : step f q b n j = step f q b m j := by
  induction n generalizing j m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [step,step]
      dsimp only
      congr 1
      apply sum_congr rfl
      intro k _
      split
      · rw [ih (j:=k) (m:=m) (by omega) (by omega)]
      · rfl

def loads (f : J → ℕ) (q : J → J → ℕ) (b : J → ℝ) (j : J) : ℝ :=
  step f q b (f j + 1) j

lemma recurrence (f : J → ℕ) (q : J → J → ℕ) (b : J → ℝ) (j : J) :
    loads f q b j = b j + ∑ k, if f k < f j then (q j k:ℝ) * loads f q b k else 0 := by
  unfold loads
  rw [step]
  dsimp only
  congr 1
  apply sum_congr rfl
  intro k _
  split
  · rename_i lt
    rw [stable f q b lt (Nat.lt_succ_self (f k))]
  · rfl

lemma through {A : Type*} [Fintype A] (p : A → ℝ) (d : A → J → ℝ)
    (f : J → ℕ) (q : J → J → ℕ) (H Y : J → ℝ) (l : ℝ)
    (paid : ∀ j, (∑ a, p a * d a j) ≤ l * H j)
    (localLaw : ∀ j, Y j = H j + ∑ k, if f k < f j then (q j k:ℝ) * Y k else 0)
    (j : J) : ∑ a, p a * loads f q (d a) j ≤ l * Y j := by
  suffices ∀ n j, f j < n → ∑ a, p a * loads f q (d a) j ≤ l * Y j from
    this (f j + 1) j (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun j lt => False.elim ((Nat.not_lt_zero (f j)) lt)
  | succ n ih =>
    intro i hi
    simp only [recurrence f q _ i,localLaw i,mul_add,sum_add_distrib,mul_sum]
    rw [sum_comm (s := (univ : Finset A))]
    apply add_le_add (paid i)
    apply sum_le_sum
    intro k _
    by_cases lt : f k < f i
    · simpa only [ite_eq_left lt,mul_sum,mul_left_comm] using
        mul_le_mul_of_nonneg_left (ih k (by omega)) (Nat.cast_nonneg (α := ℝ) (q i k))
    · simp [lt]
end Cut

/-- The cut lemma for two arbitrary solved blocks. The left counts X
are inputs. The second law Y is supplied at the residual demands H.
The conclusion constructs the target counts Z for each pair of samples
and bounds their expectation under the independent product law. -/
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
  let d (a : A) (j : J) := D j + ∑ i, (r j i:ℝ) * X a i
  have paid (j : J) : (∑ a, p a * d a j) ≤ l * H j := by
    apply le_trans _ (test j)
    simp only [d,mul_add,sum_add_distrib,← sum_mul,one,one_mul,mul_sum]
    rw [sum_comm (s := (univ : Finset A))]
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    simpa only [mul_sum,mul_left_comm] using
      mul_le_mul_of_nonneg_left (left i) (Nat.cast_nonneg (α := ℝ) (r j i))
  refine ⟨fun a b => Cut.loads (f b) q (d a),fun a b => Cut.recurrence (f b) q (d a),?_⟩
  intro j
  apply le_trans _ (mul_le_mul_of_nonneg_left (right j) nl)
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  rw [mul_left_comm l]
  exact mul_le_mul_of_nonneg_left (Cut.through p d (f b) q H (Y b) l paid (law b) j) (ns b)

#print axioms cut_order
namespace Cut
/-! Standard separation argument adapted from the Graviterra FiberDual
development. We apply it to negative counts, then round the separator. -/
def probSimplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 }

theorem convex_prob (I : Type*) [Fintype I] : Convex ℝ (probSimplex I) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hp.2, hq.2, mul_one, hab]

theorem compact_prob (I : Type*) [Fintype I] : IsCompact (probSimplex I) := by
  have closed : IsClosed (probSimplex I) := by
    unfold probSimplex
    rw [Set.ofPred_and, Set.ofPred_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  apply IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : I → ℝ) 1)) closed
  intro p hp
  refine ⟨hp.1, fun i => ?_⟩
  exact (single_le_sum (s := univ) (f := p) (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

theorem single_prob {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    Pi.single i 1 ∈ probSimplex I := by
  refine ⟨fun j => ?_, by simp⟩
  rw [Pi.single_apply]
  split <;> simp


def means {I J : Type*} [Fintype I] (f : I → J → ℝ) (p : I → ℝ) (j : J) : ℝ := ∑ i, p i * f i j


variable {I J E : Type*} [Fintype I] [Nonempty I] [Fintype J]
  [Fintype E] [Nonempty E]

def value (w z : J → ℝ) : ℝ := ∑ j, w j * z j

def height (f : I → J → ℝ) (w : J → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => value w (f i))

lemma value_le (f : I → J → ℝ) (w : J → ℝ) (i : I) :
    value w (f i) ≤ height f w :=
  le_sup' (fun a => value w (f a)) (mem_univ i)

lemma witness (f : I → J → ℝ) (w : J → ℝ) : ∃ i, height f w = value w (f i) := by
  obtain ⟨i, _, h⟩ := exists_mem_eq_sup' univ_nonempty (fun i => value w (f i))
  exact ⟨i, h⟩

omit [Nonempty I] in
lemma value_mean (f : I → J → ℝ) (p : I → ℝ) (w : J → ℝ) :
    value w (means f p) = ∑ i, p i * value w (f i) := by
  simp only [value, means, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma upper (f : I → J → ℝ) {p : I → ℝ} (hp : p ∈ probSimplex I)
    (w : J → ℝ) : value w (means f p) ≤ height f w := by
  rw [value_mean]
  calc
    _ ≤ ∑ i, p i * height f w := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (value_le f w i) (hp.1 i)
    _ = _ := by rw [← sum_mul, hp.2, one_mul]

omit [Nonempty I] [Fintype J] in
lemma convex_means (f : I → J → ℝ) : Convex ℝ (means f '' probSimplex I) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  refine ⟨_, convex_prob I hp hq ha hb hab, ?_⟩
  funext j
  simp only [means, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, sum_add_distrib, mul_sum]

omit [Nonempty I] [Fintype J] in
lemma compact_means (f : I → J → ℝ) : IsCompact (means f '' probSimplex I) := by
  refine (compact_prob I).image ?_
  unfold means
  fun_prop

/-- Separation with no sign restrictions on the scores. -/
theorem support_iff (f : I → J → ℝ) (y : J → ℝ) :
    (∃ w ∈ probSimplex I, y ≤ means f w) ↔
      ∀ c : J → ℝ, 0 ≤ c → value c y ≤ height f c := by
  classical
  constructor
  · rintro ⟨p, hp, h⟩ c hc
    exact le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hc j))
      (upper f hp c)
  · intro h
    by_contra hn
    have sep : Disjoint (means f '' probSimplex I) (Set.Ici y) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hle
      exact hn ⟨p, hp, hle⟩
    obtain ⟨L, u, v, hL, huv, hV⟩ := geometric_hahn_banach_compact_closed
      (convex_means f) (compact_means f) (convex_Ici y) isClosed_Ici sep
    have hy : v < L y := hV y Set.self_mem_Ici
    let c : J → ℝ := fun j => L (Pi.single j 1)
    have pos : 0 ≤ c := by
      intro j
      by_contra! bad
      change c j < 0 at bad
      let t := (L y - v) / (-c j)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.le) (neg_nonneg.mpr bad.le)
      have hstep : 0 ≤ (Pi.single j (1 : ℝ) : J → ℝ) :=
        fun i => (single_prob j).1 i
      have htV := hV (y + t • (Pi.single j 1 : J → ℝ))
        (le_add_of_nonneg_right (smul_nonneg ht hstep))
      rw [map_add, map_smul, smul_eq_mul] at htV
      change v < L y + t * c j at htV
      have hmul : t * (-c j) = L y - v := div_mul_cancel₀ _ (neg_ne_zero.mpr bad.ne)
      linarith
    have repr (z : J → ℝ) : L z = value c z := by
      conv_lhs => rw [pi_eq_sum_univ' z]
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
    obtain ⟨i, hi⟩ := witness f c
    have hi' : f i ∈ means f '' probSimplex I := by
      refine ⟨_, single_prob i, ?_⟩
      funext j
      simp [means, Pi.single_apply]
    have hiL := hL (f i) hi'
    rw [repr] at hy hiL
    linarith [h c pos]



lemma rounded {X : I → J → ℝ} {t : J → ℝ}
    (nx : ∀ a j, 0 ≤ X a j) (nt : ∀ j, 0 ≤ t j)
    (fails : ¬ ∃ p ∈ probSimplex I, ∀ j, (∑ a, p a * X a j) ≤ t j) :
    ∃ c : J → ℕ, ∀ a, ∑ j, (c j:ℝ) * t j < ∑ j, (c j:ℝ) * X a j := by
  have no : ¬ ∃ w ∈ probSimplex I, (-t) ≤ means (-X) w := by
    rintro ⟨p,hp,e⟩
    exact fails ⟨p,hp,fun j => by simpa [means,mul_neg,sum_neg_distrib] using e j⟩
  rw [support_iff] at no
  push Not at no
  obtain ⟨w,hw,lt⟩ := no
  let delta := value w (-t) - height (-X) w
  have pd : 0 < delta := sub_pos.mpr lt
  let z := ((∑ j, t j)+1)/delta
  have pz : 0 < z := div_pos (add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => nt j)
    zero_lt_one) pd
  let c (j : J) := ⌈z*w j⌉₊
  refine ⟨c,?_⟩
  intro a
  have low : ∑ j, (c j:ℝ) * t j ≤ z * value w t + ∑ j, t j := by
    simp only [value,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← mul_assoc,← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (mul_nonneg pz.le (hw j))).le (nt j)
  have high : z * value w (X a) ≤ ∑ j, (c j:ℝ) * X a j := by
    simp only [value,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (nx a j)
  have gap : delta ≤ value w (X a) - value w t := by
    have h := sub_le_sub_left (value_le (-X) w a) (value w (-t))
    simpa only [delta,value,Pi.neg_apply,mul_neg,sum_neg_distrib,neg_sub_neg] using h
  have gt := mul_le_mul_of_nonneg_left gap pz.le
  rw [show z * delta = (∑ j, t j)+1 from div_mul_cancel₀ _ pd.ne'] at gt
  linarith

end Cut

/-- A common integral price vector defeats every cut with a certified law
whenever the prescribed budget vector fails to dominate any order mixture. -/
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
  have no : ¬ ∃ p ∈ Cut.probSimplex I, ∀ j, (∑ a, p a * X a j) ≤ t j := by
    rintro ⟨p,⟨hp,one⟩,h⟩
    exact fails ⟨p,hp,one,h⟩
  obtain ⟨c,sep⟩ := Cut.rounded nx nt no
  refine ⟨c,sep,?_⟩
  intro S H l p hp one low high
  have pos : ∃ a, 0 < p a := by
    by_contra! bad
    exact zero_lt_one.not_ge (one ▸ sum_nonpos (s := univ) (fun a _ => bad a) : (1:ℝ) ≤ 0)
  obtain ⟨a,ha⟩ := pos
  let μ j := ∑ a, p a * X a j
  have strict : ∑ j, (c j:ℝ) * t j < ∑ j, (c j:ℝ) * μ j := by
    have h : ∑ a, p a * (∑ j, (c j:ℝ) * t j) < ∑ a, p a * (∑ j, (c j:ℝ) * X a j) :=
      sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (sep a).le (hp a))
        ⟨a,mem_univ _,mul_lt_mul_of_pos_left (sep a) ha⟩
    rw [← sum_mul,one,one_mul] at h
    simp only [μ,mul_sum]
    rw [sum_comm]
    simpa only [mul_sum,mul_left_comm] using h
  have a1 : (∑ j ∈ S, (c j:ℝ)*μ j) ≤ ∑ j ∈ S, (c j:ℝ)*H j :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (low j hj) (Nat.cast_nonneg _)
  have a2 : (∑ j ∈ Sᶜ, (c j:ℝ)*μ j) ≤ l * ∑ j ∈ Sᶜ, (c j:ℝ)*t j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (high j (mem_compl.mp hj)) (Nat.cast_nonneg _)
  rw [← sum_add_sum_compl S (fun j => (c j:ℝ)*t j),
      ← sum_add_sum_compl S (fun j => (c j:ℝ)*μ j)] at strict
  simp only [mul_sub,sum_sub_distrib]
  linarith

#print axioms cut_separator
namespace Cut
end Cut

/-- At each step increase a violating coordinate. The total unused
budget strictly decreases. Every terminal state either is the least
feasible point or proves infeasibility. -/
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
  intro bad ok step seen done
  have drop (u v) (st : step u v) : (∑ j, (t j - v j)) < ∑ j, (t j - u j) := by
    obtain ⟨j,_,lt,rfl⟩ := st
    apply sum_lt_sum
    · intro i _
      by_cases e : i = j
      · rw [e, Function.update_self]
        omega
      simp [e]
    · exact ⟨j,mem_univ _,by rw [Function.update_self]; omega⟩
  have safe (u) (hu : seen u) : h ≤ u ∧ u ≤ t ∧ ∀ v, ok v → u ≤ v := by
    induction hu with
    | refl => exact ⟨le_rfl,start,fun _ hv => hv.1⟩
    | @tail a b _ st ih =>
      obtain ⟨j,fail,room,rfl⟩ := st
      refine ⟨?_,?_,?_⟩
      · intro i
        by_cases e : i = j
        · rw [e,Function.update_self]
          exact (ih.1 j).trans (Nat.le_succ _)
        simpa [e] using ih.1 i
      · intro i
        by_cases e : i = j
        · rwa [e,Function.update_self]
        simpa [e] using ih.2.1 i
      · intro v hv i
        have rel := ih.2.2 v hv
        by_cases e : i = j
        · rw [e,Function.update_self]
          apply Nat.lt_of_le_of_ne (rel j)
          intro eq
          have old := fail.trans (mono j rel)
          rw [eq] at old
          exact hv.2.2 j old
        simpa [e] using rel i
  refine ⟨drop,?_,?_⟩
  · have stop (u) (hu : seen u) : ∃ v, seen v ∧ done v := by
      induction eq : ∑ j, (t j - u j) using Nat.strong_induction_on generalizing u with
      | ind n ih =>
        by_cases hd : done u
        · exact ⟨u,hu,hd⟩
        unfold done at hd
        push Not at hd
        obtain ⟨v,st⟩ := hd
        exact ih _ (eq ▸ drop u v st) v (.tail hu st) rfl
    exact stop h .refl
  · intro u seen_u terminal
    obtain ⟨hu,ut,least⟩ := safe u seen_u
    by_cases good : ∀ j, ¬ bad u j
    · exact .inl ⟨⟨hu,ut,good⟩,least⟩
    right
    push Not at good
    obtain ⟨j,hj⟩ := good
    rintro ⟨v,hv⟩
    have rel := least v hv
    have eq : u j = v j := by
      apply le_antisymm (rel j)
      by_contra! lt
      exact terminal _ ⟨j,hj,lt.trans_le (hv.2.1 j),rfl⟩
    have old := hj.trans (mono j rel)
    rw [eq] at old
    exact hv.2.2 j old

#print axioms least_prefix
namespace Cut
end Cut
end Graviterra.Delay
end

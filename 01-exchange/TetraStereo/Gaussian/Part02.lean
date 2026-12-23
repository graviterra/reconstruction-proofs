module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TetraStereo.Gaussian.Part01

@[expose] public section

section ScalarSquare

/-!
# Graviterra — exchanging two operators by a square of rational tests

A countable family of one-coordinate budgets excludes only countably many
scalars. At any remaining scalar, two uses of the specialization estimate
in opposite orders give exactly equal ranks for every joint test.
The indices in ℕ select distinct rational specializations.
-/

noncomputable section
namespace Graviterra.ScalarSquare

open Finset

/-- Specialization errors across an arbitrary family of candidate scalars. -/
theorem exceptional {E I : Type*} [Countable I] (r : I → E → ℝ) (g h : I → ℝ)
    (budget : ∀ i, ∀ F : Finset E, ∑ c ∈ F, |r i c - g i| ≤ h i) :
    {c | ∃ i, r i c ≠ g i}.Countable := by
  let d (i : I) (c : E) := |r i c - g i|
  have hc (i : I) : (Function.support (d i)).Countable :=
    (summable_of_sum_le (fun c => abs_nonneg (r i c - g i)) (budget i)).countable_support
  apply (Set.countable_iUnion hc).mono
  rintro c ⟨i, hi⟩
  exact Set.mem_iUnion.mpr ⟨i, abs_ne_zero.mpr (sub_ne_zero.mpr hi)⟩

/-- Mean-free form of the comparison with a square of n² evaluations. -/
theorem square_bound (v h k : ℝ) (x : ℕ → ℝ) (R : ℕ → ℕ → ℝ) (n : ℕ)
    (outer : ∑ i ∈ range n, |x i - v| ≤ h)
    (inner : ∀ i, ∑ j ∈ range n, |R i j - x i| ≤ k) :
    |(∑ i ∈ range n, ∑ j ∈ range n, R i j) - n * ((n : ℝ) * v)| ≤
      (n : ℝ) * (h + k) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ho := (abs_sum_le_sum_abs (fun i => x i - v) (range n)).trans outer
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at ho
  have hi : ∑ i ∈ range n, |(∑ j ∈ range n, R i j) - n * x i| ≤ (n : ℝ) * k := by
    have hb := sum_le_sum (s := range n) (fun i _ =>
      (abs_sum_le_sum_abs (fun j => R i j - x i) (range n)).trans (inner i))
    simpa only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] using hb
  have h₁ := (abs_sum_le_sum_abs
    (fun i => (∑ j ∈ range n, R i j) - n * x i) (range n)).trans hi
  rw [sum_sub_distrib, ← mul_sum] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ho hn
  rw [← abs_of_nonneg hn, ← abs_mul, mul_sub, abs_of_nonneg hn] at h₂
  rw [mul_add, add_comm ((n : ℝ) * h)]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

/-- For a test R(s,t), a and b are its ranks at (U,C) and (C,U),
x and y give its ranks at (qᵢ,C) and (C,qⱼ), respectively. -/
theorem exchange (a b h k : ℝ) (x y : ℕ → ℝ) (R : ℕ → ℕ → ℝ)
    (left : ∀ n, ∑ i ∈ range n, |x i - a| ≤ h)
    (right : ∀ n, ∑ j ∈ range n, |y j - b| ≤ k)
    (row : ∀ i n, ∑ j ∈ range n, |R i j - x i| ≤ k)
    (col : ∀ j n, ∑ i ∈ range n, |R i j - y j| ≤ h) :
    a = b := by
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_gt ((h + k + (k + h)) / |a - b|)
  let n := m + 1
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hm' : (m : ℝ) < n := Nat.cast_lt.mpr (Nat.lt_succ_self _)
  have ha := square_bound a h k x R n (left n) (fun i => row i n)
  have hb := square_bound b k h y (fun j i => R i j) n (right n) (fun j => col j n)
  rw [sum_comm] at hb
  rw [abs_sub_comm] at ha
  have htot := (abs_sub_le _ _ _).trans (add_le_add ha hb)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hn, ← mul_add] at htot
  exact not_lt_of_ge (le_of_mul_le_mul_left htot hn) ((div_lt_iff₀ hp).mp (hm.trans hm'))

/-- The hypotheses are the single-variable bounds at U with ordinary scalar
parameters, and the one-variable budgets over all candidates at rational
specializations of the other coordinate. There is no joint equality assumed. -/
theorem cocountable_exchange {E I : Type*} [Countable I]
    (a b : I → E → ℝ) (h k : I → ℝ) (R : I → ℕ → ℕ → ℝ)
    (x y : I → ℕ → E → ℝ) (u v : I → ℕ → ℝ)
    (left : ∀ i c n, ∑ j ∈ range n, |x i j c - a i c| ≤ h i)
    (right : ∀ i c n, ∑ j ∈ range n, |y i j c - b i c| ≤ k i)
    (rows : ∀ i j n, ∑ l ∈ range n, |R i j l - u i j| ≤ k i)
    (cols : ∀ i j n, ∑ l ∈ range n, |R i l j - v i j| ≤ h i)
    (row_candidates : ∀ i j, ∀ F : Finset E, ∑ c ∈ F, |x i j c - u i j| ≤ k i)
    (col_candidates : ∀ i j, ∀ F : Finset E, ∑ c ∈ F, |y i j c - v i j| ≤ h i) :
    {c | ∃ i, a i c ≠ b i c}.Countable := by
  have hr := exceptional (fun p : I × ℕ => x p.1 p.2) (fun p => u p.1 p.2)
    (fun p => k p.1) (fun p => row_candidates p.1 p.2)
  have hc := exceptional (fun p : I × ℕ => y p.1 p.2) (fun p => v p.1 p.2)
    (fun p => h p.1) (fun p => col_candidates p.1 p.2)
  apply (hr.union hc).mono
  rintro c ⟨i, hi⟩
  by_contra hbad
  apply hi
  apply exchange _ _ (h i) (k i) (fun j => x i j c) (fun j => y i j c)
    (R i) (left i c) (right i c)
  · intro j n
    have he : x i j c = u i j := by
      by_contra hf
      exact hbad (Or.inl ⟨(i, j), hf⟩)
    rw [he]
    exact rows i j n
  · intro j n
    have he : y i j c = v i j := by
      by_contra hf
      exact hbad (Or.inr ⟨(i, j), hf⟩)
    rw [he]
    exact cols i j n

#print axioms exceptional
#print axioms square_bound
#print axioms exchange
#print axioms cocountable_exchange

end Graviterra.ScalarSquare
end

end ScalarSquare

section ScalarRows

/-!
# Graviterra — one finite observation has countably many exceptions

A shared injective sequence of comparison maps joins two commuting
families. One family contains an infinite orbit over the other family.
The square argument now gives the exchange at every candidate outside
a countable set, for this observation.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms Cardinal ScalarSquare
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {n : ℕ}

def mix (C : E → V →+ V) (q : ℕ → E) (U : ℕ → V →+ V) :
    ℕ ⊕ ℕ → V →+ V := Sum.elim (C ∘ q) U

/-- An orbit in the stabilizer of the old observations and ordinary scalars.
All conditions concern the original operators and basic arithmetic ranks.
No agreement of scalar observations is assumed. -/
structure Setup (H : Ambient S) (D : Old V) (C : E → V →+ V) (q : ℕ → E)
    (U : ℕ → V →+ V) : Prop where
  ranks : Ranks H
  old : InAmbient H D
  inj : Injective q
  ordinary : Family H C
  joint : Family H (mix C q U)
  commute : ∀ c i x, C c (U i x) = U i (C c x)
  keepC : ∀ c, Preserves D (C c)
  keepU : ∀ i, Preserves D (U i)
  orbit : ∀ i, ∃ L : V ≃+ V, H.alg.has (ScalarTerms.graph L) ∧ Preserves D L ∧
    (∀ x, L (U 0 x) = U i (L x)) ∧ ∀ c x, L (C c x) = C c (L x)

variable (M : Setup H D C q U) {P : Set (Sorts Unit n → V)}

include M in
theorem outer (hp : D.has P) (c : E) (m : ℕ) :
    (∑ j ∈ Finset.range m, |value S P (C (q j)) (C c) - value S P (U 0) (C c)|)
      ≤ 2 * (n : ℝ) ∧
    (∑ j ∈ Finset.range m, |value S P (C c) (C (q j)) - value S P (C c) (U 0)|)
      ≤ 2 * (n : ℝ) := by
  have s : Stable (mix C q U) P := by
    rintro (i|i)
    · exact M.keepC (q i) hp
    exact M.keepU i hp
  have comm (a : ℕ ⊕ ℕ) (x : V) :
      C c (mix C q U a x) = mix C q U a (C c x) := by
    cases a with
    | inl i => exact M.ordinary.commute c (q i) x
    | inr i => exact M.commute c i x
  obtain ⟨h₁,h₂⟩ := both M.ranks M.joint (M.old hp) s (M.ordinary.has c) comm
  have eq (i : ℕ) :
      value S P (U i) (C c) = value S P (U 0) (C c) ∧
      value S P (C c) (U i) = value S P (C c) (U 0) := by
    obtain ⟨L,hl,hpL,hu,hc⟩ := M.orbit i
    have hu0 : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
    exact ⟨transport M.ranks hl (M.old hp) (hpL hp) hu0 (M.ordinary.has c) hu (hc c),
      transport M.ranks hl (M.old hp) (hpL hp) (M.ordinary.has c) hu0 (hc c) hu⟩
  exact ⟨Budget.sequence (h₁.orbit Sum.inr Sum.inr_injective (fun i => (eq i).1))
      Sum.inl Sum.inl_injective m,
    Budget.sequence (h₂.orbit Sum.inr Sum.inr_injective (fun i => (eq i).2))
      Sum.inl Sum.inl_injective m⟩

include M in
theorem one_exceptional (hp : D.has P) :
    {c | value S P (U 0) (C c) ≠ value S P (C c) (U 0)}.Countable := by
  let : Nonempty E := ⟨q 0⟩
  have hh (j : ℕ) := both M.ranks M.ordinary (M.old hp)
    (fun a => M.keepC a hp) (M.ordinary.has (q j)) (M.ordinary.commute (q j))
  choose u hu using fun j => (hh j).2
  choose v hv using fun j => (hh j).1
  have hx := exceptional (fun j c => value S P (C (q j)) (C c)) u
    (fun _ => 2 * (n : ℝ)) hu
  have hy := exceptional (fun j c => value S P (C c) (C (q j))) v
    (fun _ => 2 * (n : ℝ)) hv
  apply (hx.union hy).mono
  intro c hc
  by_contra h
  apply hc
  apply ScalarSquare.exchange _ _ (2 * (n : ℝ)) (2 * (n : ℝ))
    (fun i => value S P (C (q i)) (C c)) (fun i => value S P (C c) (C (q i)))
    (fun i j => value S P (C (q i)) (C (q j))) (fun m => (outer M hp c m).1)
    (fun m => (outer M hp c m).2)
  · intro j m
    have he : value S P (C (q j)) (C c) = u j := by
      by_contra ne
      exact h (Or.inl ⟨j,ne⟩)
    rw [he]
    exact Budget.sequence (hu j) q M.inj m
  intro j m
  have he : value S P (C c) (C (q j)) = v j := by
    by_contra ne
    exact h (Or.inr ⟨j,ne⟩)
  rw [he]
  exact Budget.sequence (hv j) q M.inj m

#print axioms outer
#print axioms one_exceptional

end Graviterra.ScalarTable
end

end ScalarRows

section ScalarMetric

/-!
# Graviterra — metric estimates for varying a finite observation

The only geometric hypotheses are those used in the projection and
graph rank theorems. In particular modularity and uniform continuity of
the projected test ranks follow from those hypotheses.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {P Q R : Set (I → V)} {n : ℕ}
  (T : Ranks H) [Fintype I] [Fintype J]

def rect (P : Set (I → V)) (Q : Set (J → V)) : Set (I ⊕ J → V) :=
  {w | w ∘ Sum.inl ∈ P ∧ w ∘ Sum.inr ∈ Q}

lemma rect_has {B : Set (J → V)} (hp : H.alg.has P) (hb : H.alg.has B) :
    H.alg.has (rect P B) :=
  H.alg.cap (H.alg.pull Sum.inl hp) (H.alg.pull Sum.inr hb)

theorem rect_d {B : Set (J → V)} (hp : H.alg.has P) (hb : H.alg.has B) :
    S.G.d (rect P B) = S.G.d P + S.G.d B := by
  have l : left (rect P B) = P := by
    ext u
    exact ⟨fun ⟨v,h,e⟩ => e ▸ h.1, fun h => ⟨Sum.elim u 0,⟨h,H.zero hb⟩,rfl⟩⟩
  have k : kernel (rect P B) = B := by
    ext v
    exact ⟨fun h => h.2,fun h => ⟨H.zero hp,h⟩⟩
  rw [S.G.nullity (H.label (rect_has hp hb)),l,k]

def addMap : (I ⊕ I → V) →+ (I → V) := select Sum.inl + select Sum.inr

omit [Fintype I] in
lemma add_eq (P Q : Set (I → V)) :
    addMap '' rect P Q = plus P Q := by
  ext w
  exact ⟨fun ⟨z,hz,e⟩ => ⟨_,hz.1,_,hz.2,e⟩,fun ⟨u,hu,v,hv,e⟩ => ⟨Sum.elim u v,⟨hu,hv⟩,e⟩⟩

include T

theorem modular (hp : H.alg.has P) (hq : H.alg.has Q) :
    S.G.d (plus P Q) + S.G.d (P ∩ Q) = S.G.d P + S.G.d Q := by
  have hg : H.alg.has (plot (addMap (I := I))) := by
    have hh := equal_sum T (fun i : I => Sum.inl (.inl i) : I → (I ⊕ I) ⊕ I)
      (fun i => .inl (.inr i)) Sum.inr
    convert hh using 1
    ext u
    exact eq_comm
  have hold := rect_has hp hq
  let K := part (addMap (V := V) (I := I)) (rect P Q)
  have l : left K = P ∩ Q := by
    ext u
    constructor
    · rintro ⟨w,hw,rfl⟩
      have he : w ∘ Sum.inl + w ∘ Sum.inr = 0 := hw.2
      have hu := H.diff hq (H.zero hq) hw.1.2
      rw [zero_sub,← eq_neg_of_add_eq_zero_left he] at hu
      exact ⟨hw.1.1,hu⟩
    intro hu
    have hneg := H.diff hq (H.zero hq) hu.2
    rw [zero_sub] at hneg
    exact ⟨Sum.elim u (-u),⟨⟨hu.1,hneg⟩,add_neg_cancel u⟩,rfl⟩
  have k : kernel K = {0} := by
    ext v
    constructor
    · intro hv
      have he : (0 : I → V) + v = 0 := hv.2
      exact (zero_add v).symm.trans he
    intro hv
    have he : v = 0 := hv
    rw [he]
    exact ⟨⟨H.zero hp,H.zero hq⟩,zero_add _⟩
  have eq : S.G.d K = S.G.d (P ∩ Q) := by
    rw [S.G.nullity (H.label (part_has hg hold)),l,k,T.empty,add_zero]
  have e := nullity T hg hold
  rw [rect_d hp hq,add_eq,eq] at e
  exact e.symm

theorem intersect_loss (hp : H.alg.has P) (hq : H.alg.has Q) (hr : H.alg.has R) :
    S.G.d (P ∩ R) - S.G.d (Q ∩ R) ≤ S.G.d P - S.G.d (P ∩ Q) := by
  have h := modular T (H.alg.cap hp hr) (H.alg.cap hp hq)
  have hu := mono T (plus_has T (H.alg.cap hp hr) (H.alg.cap hp hq)) hp (by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    simpa only [zero_sub,sub_neg_eq_add] using H.diff hp hx.1 (H.diff hp (H.zero hp) hy.1))
  have hi := mono T (H.alg.cap (H.alg.cap hp hr) (H.alg.cap hp hq)) (H.alg.cap hq hr)
    (fun _ e => ⟨e.2.2,e.1.2⟩)
  linarith only [h,hu,hi]

omit T [Fintype I] in
def dist (S : Space V κ) (P Q : Set (I → V)) :=
  S.G.d P + S.G.d Q - 2 * S.G.d (P ∩ Q)

theorem projected_difference {B : (I → V) → (J → V)}
    (hb : H.alg.has (plot B)) (hp : H.alg.has P) (hq : H.alg.has Q) (hr : H.alg.has R) :
    S.G.d (B '' (P ∩ R)) - S.G.d (B '' (Q ∩ R)) ≤ dist S P Q := by
  have a := nullity T hb (H.alg.cap hp hr)
  have b := nullity T hb (H.alg.cap hq hr)
  have e (A : Set (I → V)) : part B (A ∩ R) = A ∩ part B R := by
    ext u
    exact and_assoc
  rw [e] at a b
  have d := intersect_loss T hq hp (part_has hb hr)
  rw [inter_comm Q P] at d
  unfold dist
  linarith only [a,b,d,intersect_loss T hp hq hr]

theorem lipschitz {X Y : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (hy : H.alg.has (ScalarTerms.graph Y)) {A B : Set (Sorts Unit n → V)}
    (ha : H.alg.has A) (hb : H.alg.has B) :
    |value S A X Y - value S B X Y| ≤ dist S A B := by
  let i : Unit → Sorts Unit n := Sum.inl
  have hi := select_has H.alg i
  have hr := H.alg.cap (H.alg.test (I := Unit) (n := n) hx false) (H.alg.test hy true)
  have l := projected_difference T hi ha hb hr
  have r := projected_difference T hi hb ha hr
  have he : dist S B A = dist S A B := by unfold dist; rw [inter_comm B A,add_comm]
  rw [he] at r
  unfold value
  rw [← T.one (H.alg.observe ha hx hy),← T.one (H.alg.observe hb hx hy),first_out,first_out]
  exact abs_sub_le_iff.mpr ⟨l,r⟩

#print axioms modular
#print axioms intersect_loss
#print axioms lipschitz

end Graviterra.ScalarTable
end

end ScalarMetric

section ScalarSyntax

/-!
# Graviterra — countability of the positive primitive diagram

Predicates start at a countable collection, possibly of different arities.
At each depth only conjunction and one-coordinate existential projection
are needed. Substitution, including assignment of zero, pushes through
both constructors without increasing depth. All finite arities are
covered, with no choice of a skeleton for the finite types.
-/

noncomputable section
namespace Graviterra.ScalarSyntax

open Set Function ScalarWitness ScalarTerms
variable {V I J K : Type} [AddCommGroup V]

def sub (f : I → Option J) (P : Set (I → V)) :=
  {v : J → V | plug v 0 ∘ f ∈ P}

def drop (P : Set (Option I → V)) := {u | ∃ v, plug u v ∈ P}

def push (f : I → Option J) : Option I → Option (Option J)
  | none => some none
  | some i => (f i).map some

theorem sub_sub (f : I → Option J) (g : J → Option K) (P : Set (I → V)) :
    sub g (sub f P) = sub (fun i => (f i).bind g) P := by
  ext u
  have e : plug (plug u 0 ∘ g) 0 ∘ f = plug u 0 ∘ (fun i => (f i).bind g) := by
    funext i
    cases h : f i <;> simp [h,plug]
  simp only [sub,mem_ofPred_eq,e]

theorem sub_drop (f : I → Option J) (P : Set (Option I → V)) :
    sub f (drop P) = drop (sub (push f) P) := by
  ext u
  have e (v : V) : plug (plug u 0 ∘ f) v = plug (plug u v) 0 ∘ push f := by
    funext i
    cases i with
    | none => rfl
    | some i => cases h : f i <;> simp [h,plug,push]
  simp only [sub,drop,mem_ofPred_eq,e]

/-- A list of predicates with a countable index set and finite arities. -/
structure ListOf (V : Type) where
  index : Type
  [small : Countable index]
  sort : index → Type
  [fin : ∀ a, Fintype (sort a)]
  pred : ∀ a, Set (sort a → V)

attribute [instance] ListOf.small ListOf.fin

variable (L : ListOf V)

def atoms (I : Type) : Set (Set (I → V)) :=
  insert univ (⋃ a : L.index, range fun f : L.sort a → Option I => sub f (L.pred a))

def next (A : Set (Set (I → V))) (B : Set (Set (Option I → V))) : Set (Set (I → V)) :=
  A ∪ range (fun p : A × A => p.1.val ∩ p.2.val) ∪ (drop '' B)

def levels : ℕ → (I : Type) → Set (Set (I → V))
  | 0,I => atoms L I
  | n+1,I => next (levels n I) (levels n (Option I))

def finite (I : Type) := ⋃ n, levels L n I

lemma sub_mem (f : I → Option J) (n : ℕ) {P : Set (I → V)} (h : P ∈ levels L n I) :
    sub f P ∈ levels L n J := by
  induction n generalizing I J with
  | zero =>
    rcases h with (rfl|hp)
    · exact Or.inl rfl
    obtain ⟨a,⟨g,rfl⟩⟩ := mem_iUnion.mp hp
    exact Or.inr (mem_iUnion.mpr ⟨a,_,(sub_sub g f _).symm⟩)
  | succ n ih =>
    rcases h with ((h|⟨⟨p,q⟩,rfl⟩)|⟨R,hr,rfl⟩)
    · exact Or.inl (Or.inl (ih f h))
    · exact Or.inl (Or.inr ⟨(⟨_,ih f p.property⟩,⟨_,ih f q.property⟩),rfl⟩)
    exact Or.inr ⟨_,ih (push f) hr,(sub_drop f _).symm⟩

lemma levels_mono (I : Type) : Monotone (fun n => levels L n I) :=
  monotone_nat_of_le_succ fun _ _ hp => Or.inl (Or.inl hp)

lemma level_countable (n : ℕ) (I : Type) [Fintype I] : (levels L n I).Countable := by
  classical
  induction n generalizing I with
  | zero =>
    exact (countable_iUnion (fun a => countable_range
      (fun f : L.sort a → Option I => sub f (L.pred a)))).insert _
  | succ n ih =>
    let : Countable (levels L n I) := (ih I).to_subtype
    exact ((ih I).union (countable_range _)).union ((ih (Option I)).image _)

theorem finite_countable (I : Type) [Fintype I] : (finite L I).Countable :=
  countable_iUnion (fun n => level_countable L n I)

lemma pred_mem (a : L.index) : L.pred a ∈ finite L (L.sort a) :=
  mem_iUnion.mpr ⟨0,Or.inr (mem_iUnion.mpr ⟨a,some,rfl⟩)⟩

def diagram (hd : {u : Bool → V | u false = u true} ∈ finite L Bool) : Old V where
  has := fun {I} P => P ∈ finite L I
  full := mem_iUnion.mpr ⟨0,Or.inl rfl⟩
  cap := by
    intro I _ P Q hp hq
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    obtain ⟨m,hm⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨max n m + 1, Or.inl (Or.inr
      ⟨(⟨_,levels_mono L I (le_max_left _ m) hn⟩,
        ⟨_,levels_mono L I (le_max_right n _) hm⟩),rfl⟩)⟩
  sub := by
    intro I J _ _ f P h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨n,sub_mem L f n hn⟩
  drop := by
    intro I _ P hp
    obtain ⟨n,h⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨n+1,Or.inr ⟨P,h,rfl⟩⟩
  diag := hd

theorem generated (D : Old V) (incl : ∀ a, D.has (L.pred a))
    [Fintype I] {P : Set (I → V)} (h : P ∈ finite L I) : D.has P := by
  obtain ⟨n,hp⟩ := mem_iUnion.mp h
  clear h
  induction n generalizing I with
  | zero =>
    rcases hp with (rfl|h)
    · exact D.full
    obtain ⟨a,⟨f,rfl⟩⟩ := mem_iUnion.mp h
    exact D.sub f (incl a)
  | succ n ih =>
    rcases hp with ((h|⟨⟨p,q⟩,rfl⟩)|⟨Q,hq,rfl⟩)
    · exact ih h
    · exact D.cap (ih p.property) (ih q.property)
    exact D.drop (ih hq)

#print axioms finite_countable
#print axioms diagram
#print axioms generated

end Graviterra.ScalarSyntax
end

end ScalarSyntax

section ScalarContinuity

/-!
# Graviterra — continuity of the operations used in the old diagram

All estimates take place on the distinguished labels. Images, inverse
images and intersections are nonexpanding for symmetric rank distance.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {P Q R A B : Set (I → V)}
  (T : Ranks H) [Fintype I] [Fintype J]

omit [Fintype I] in
theorem dist_symm (S : Space V κ) (P Q : Set (I → V)) : dist S P Q = dist S Q P := by
  unfold dist
  rw [inter_comm P Q,add_comm (S.G.d P)]

omit [Fintype I] in
theorem dist_self (S : Space V κ) (P : Set (I → V)) : dist S P P = 0 := by
  unfold dist
  rw [inter_self,two_mul,sub_self]

include T

theorem dist_nonneg (hp : H.alg.has P) (hq : H.alg.has Q) : 0 ≤ dist S P Q := by
  have h := H.alg.cap hp hq
  unfold dist
  linarith only [mono T h hp inter_subset_left,mono T h hq inter_subset_right]

theorem dist_zero (hp : H.alg.has P) (hq : H.alg.has Q) (h : dist S P Q ≤ 0) : P = Q := by
  have hi := H.alg.cap hp hq
  unfold dist at h
  have l := mono T hi hp inter_subset_left
  have r := mono T hi hq inter_subset_right
  have hl : P ∩ Q = P := by
    by_contra he
    linarith only [h,r,T.strict hi hp inter_subset_left he]
  have hr : P ∩ Q = Q := by
    by_contra he
    linarith only [h,l,T.strict hi hq inter_subset_right he]
  exact hl.symm.trans hr

theorem triangle (hp : H.alg.has P) (hq : H.alg.has Q) (hr : H.alg.has R) :
    dist S P R ≤ dist S P Q + dist S Q R := by
  have h := intersect_loss T hq hp hr
  rw [inter_comm Q P] at h
  unfold dist
  linarith only [h]

theorem inter_dist (hp : H.alg.has P) (hq : H.alg.has Q) (hr : H.alg.has R) :
    dist S (P ∩ R) (Q ∩ R) ≤ dist S P Q := by
  have e : P ∩ R ∩ (Q ∩ R) = P ∩ Q ∩ R := by ext; simp; grind
  have a := intersect_loss T hp (H.alg.cap hp hq) hr
  have b := intersect_loss T hq (H.alg.cap hp hq) hr
  rw [inter_eq_self_of_subset_right inter_subset_left] at a
  rw [inter_eq_self_of_subset_right inter_subset_right] at b
  unfold dist
  rw [e]
  linarith only [a,b]

theorem inter_both (hp : H.alg.has P) (hq : H.alg.has Q)
    (ha : H.alg.has A) (hb : H.alg.has B) :
    dist S (P ∩ Q) (A ∩ B) ≤ dist S P A + dist S Q B := by
  refine (triangle T (H.alg.cap hp hq) (H.alg.cap ha hq) (H.alg.cap ha hb)).trans ?_
  refine add_le_add (inter_dist T hp ha hq) ?_
  rw [inter_comm A Q,inter_comm A B]
  exact inter_dist T hq hb ha

theorem image_dist {f : (I → V) → (J → V)} (hf : H.alg.has (plot f))
    (hp : H.alg.has P) (hq : H.alg.has Q) : dist S (f '' P) (f '' Q) ≤ dist S P Q := by
  have hi := H.alg.cap hp hq
  have h := mono T (image_has hf hi) (H.alg.cap (image_has hf hp) (image_has hf hq))
    (image_inter_subset f P Q)
  have l := mono T (part_has hf hi) (part_has hf hp) (fun _ e => ⟨e.1.1,e.2⟩)
  have r := mono T (part_has hf hi) (part_has hf hq) (fun _ e => ⟨e.1.2,e.2⟩)
  unfold dist
  linarith only [nullity T hf hp,nullity T hf hq,nullity T hf hi,h,l,r]

omit T in
lemma pre_has {f : (I → V) → (J → V)} {Y : Set (J → V)} (hf : H.alg.has (plot f))
    (hy : H.alg.has Y) : H.alg.has (f ⁻¹' Y) := by
  have eq : f ⁻¹' Y = left (plot f ∩ {u | u ∘ Sum.inr ∈ Y}) := by
    ext v
    constructor
    · intro h
      exact ⟨Sum.elim v (f v),⟨rfl,h⟩,rfl⟩
    rintro ⟨u,⟨e,h⟩,rfl⟩
    change f (u ∘ Sum.inl) ∈ Y
    exact (show u ∘ Sum.inr = f (u ∘ Sum.inl) from e) ▸ h
  rw [eq]
  exact left_has (H.alg.cap hf (H.alg.pull Sum.inr hy))

theorem pre_dim {f : (I → V) → (J → V)} {Y : Set (J → V)} (hf : H.alg.has (plot f))
    (hy : H.alg.has Y) :
    S.G.d (f ⁻¹' Y) = S.G.d (Y ∩ f '' univ) + S.G.d (part f univ) := by
  have eq : part f (f ⁻¹' Y) = part f univ := by
    ext v
    exact ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨show f v ∈ Y by rw [h.2]; exact H.zero hy,h.2⟩⟩
  have he : f '' (f ⁻¹' Y) = Y ∩ f '' univ := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v,mem_univ _,rfl⟩
    rintro ⟨hy,v,_,rfl⟩
    exact ⟨v,hy,rfl⟩
  rw [nullity T hf (pre_has hf hy),eq,he]

theorem pre_dist {f : (I → V) → (J → V)} {Y Z : Set (J → V)}
    (hf : H.alg.has (plot f)) (hy : H.alg.has Y) (hz : H.alg.has Z) :
    dist S (f ⁻¹' Y) (f ⁻¹' Z) ≤ dist S Y Z := by
  have h := inter_dist T hy hz (image_has hf H.alg.full)
  unfold dist at *
  rw [← preimage_inter,pre_dim T hf hy,pre_dim T hf hz,pre_dim T hf (H.alg.cap hy hz)]
  rw [show Y ∩ f '' univ ∩ (Z ∩ f '' univ) = Y ∩ Z ∩ f '' univ by ext; simp; grind] at h
  linarith only [h]

omit T in
theorem sub_graph (D : Old V) (f : I → Option J) : D.has (plot (fun u => plug u 0 ∘ f)) := by
  let b (i : I) (x : Bool) : Option (J ⊕ I) :=
    if x then (f i).map Sum.inl else some (.inr i)
  have e : plot (V := V) (fun u => plug u 0 ∘ f) =
      {v : J ⊕ I → V | ∀ i, plug v 0 (b i false) = plug v 0 (b i true)} := by
    ext v
    simp only [plot,mem_ofPred_eq,funext_iff,comp_apply]
    apply forall_congr'
    intro i
    cases h : f i <;> simp [h,b,plug]
  rw [e]
  exact D.all _ (fun i => D.sub (b i) D.diag)

theorem sub_dist (f : I → Option J) (hp : H.alg.has P) (hq : H.alg.has Q) :
    dist S (ScalarSyntax.sub f P) (ScalarSyntax.sub f Q) ≤ dist S P Q :=
  pre_dist T (sub_graph H.alg f) hp hq

omit T [Fintype I] in
lemma drop_eq (Y : Set (Option I → V)) :
    ScalarSyntax.drop Y = select some '' Y := by
  ext u
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨plug u v,hv,rfl⟩
  rintro ⟨w,hw,rfl⟩
  have e : plug (select some w) (w none) = w := by funext i; cases i <;> rfl
  exact ⟨w none,by rwa [e]⟩

theorem drop_dist {Y Z : Set (Option I → V)} (hy : H.alg.has Y) (hz : H.alg.has Z) :
    dist S (ScalarSyntax.drop Y) (ScalarSyntax.drop Z) ≤ dist S Y Z := by
  rw [drop_eq,drop_eq]
  exact image_dist T (select_has H.alg some) hy hz

#print axioms triangle
#print axioms inter_both
#print axioms image_dist
#print axioms pre_dist
#print axioms sub_dist
#print axioms drop_dist

end Graviterra.ScalarTable
end

end ScalarContinuity

section ScalarDirect

/-!
# Graviterra — direct exchange theorem for a separable old diagram

An infinite orbit over a commuting scalar family, with injective
differences and shared comparisons, suffices. The conclusion is a single
rational change of coordinates fixing every old predicate in every arity.
The doubled version is an involution. All rank comparisons of formulas
are conclusions of the theorem.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms ScalarExchange Cardinal
open scoped Cardinal

variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {n : ℕ}

def Dense (S : Space V κ) (D : Old V) : Prop :=
  ∀ n : ℕ, ∃ p : ℕ → Set (Sorts Unit n → V), (∀ i, D.has (p i)) ∧
    ∀ P : Set (Sorts Unit n → V), D.has P → ∀ ε : ℝ, 0 < ε → ∃ i, dist S P (p i) < ε

def pairOp (X Y : V →+ V) : Bool → V → V
  | false => X
  | true => Y

variable (M : Setup H D C q U)

include M in
theorem countable_exceptions (sep : Dense S D) :
    {c | ¬ SameRanks S D (pairOp (U 0) (C c))}.Countable := by
  choose p old near using sep
  let bad (n i : ℕ) := {c | value S (p n i) (U 0) (C c) ≠ value S (p n i) (C c) (U 0)}
  have count (n i) : (bad n i).Countable := one_exceptional M (old n i)
  apply (countable_iUnion (fun n => countable_iUnion (count n))).mono
  intro c hc
  by_contra hbad
  apply hc
  intro n P hp
  change value S P (U 0) (C c) = value S P (C c) (U 0)
  by_contra ne
  let δ := |value S P (U 0) (C c) - value S P (C c) (U 0)|
  have pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨i,hi⟩ := near n P hp (δ/2) (half_pos pos)
  have e : value S (p n i) (U 0) (C c) = value S (p n i) (C c) (U 0) := by
    by_contra no
    exact hbad (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,no⟩⟩)
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have h₁ := lipschitz M.ranks hu (M.ordinary.has c) (M.old hp) (M.old (old n i))
  have h₂ := lipschitz M.ranks (M.ordinary.has c) hu (M.old hp) (M.old (old n i))
  rw [e] at h₁
  rw [abs_sub_comm] at h₂
  have h := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  exact (not_lt_of_ge h) (show dist S P (p n i) + dist S P (p n i) < δ by linarith only [hi])

include M in
lemma facts {c : E} (hc : SameRanks S D (pairOp (U 0) (C c))) :
    Facts H D (pairOp (U 0) (C c)) := by
  refine ⟨M.old,?_,hc⟩
  rintro (_|_)
  · exact M.joint.has (.inr 0)
  exact M.ordinary.has c

variable (K : Type) [Field K] [Module K V]

def Conjugate (D : Old V) (X Y : V →+ V) : Prop :=
  ∃ g : V ≃ₗ[K] V, (∀ x, g (X x) = Y (g x)) ∧ (∀ x, g (Y x) = X (g x)) ∧
    ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P → ∀ v, v ∈ P ↔ g ∘ v ∈ P

def Swap (D : Old V) (X Y : V →+ V) : Prop :=
  ∃ g : (V × V) ≃ₗ[K] (V × V), Involutive g ∧
    (∀ x, g (double X x) = double Y (g x)) ∧
    (∀ x, g (double Y x) = double X (g x)) ∧
    ∀ {I : Type} [Fintype I] {P : Set (I → V)}, D.has P →
      ∀ v, onBoth P v ↔ onBoth P (g ∘ v)

include M in
theorem direct (sep : Dense S D) (lin : WithLinear D K) (hκ : ℵ₀ < κ) (size : #(V ⊕ V) ≤ κ) :
    ∃ bad : Set E, bad.Countable ∧ ∀ c ∉ bad,
      Conjugate K D (U 0) (C c) ∧ Swap K D (U 0) (C c) := by
  refine ⟨_,countable_exceptions M sep,?_⟩
  intro c hc
  change ¬¬SameRanks S D (pairOp (U 0) (C c)) at hc
  rw [not_not] at hc
  have h := facts M (c := c) hc
  obtain ⟨g,he,hg,_⟩ := simultaneous K h lin hκ size
  obtain ⟨j,hi,hj,hp⟩ := involution K h lin hκ size
  exact ⟨⟨g,he false,he true,hg⟩,⟨j,hi,hj false,hj true,hp⟩⟩

#print axioms countable_exceptions
#print axioms direct

end Graviterra.ScalarTable
end

end ScalarDirect

section ScalarClosed

/-!
# Graviterra — the rank closure of an old diagram

We form the actual closure inside the arithmetic labels. It is a diagram,
has the original countable family dense when the finite fragment is
countable, and is preserved by each arithmetic operator preserving the
finite fragment. Arithmetic graph membership matters in the last step.
-/

noncomputable section
namespace Graviterra.ScalarClosed

open Set Function ScalarWitness ScalarMeets ScalarTerms ScalarTable Cardinal
variable {V I : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {P Q : Set (I → V)}

def Approximated (S : Space V κ) (D : Old V) (P : Set (I → V)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q, D.has Q ∧ ScalarTable.dist S P Q < ε

lemma exact_point (S : Space V κ) (h : D.has P) : Approximated S D P :=
  fun _ hε => ⟨P,h,(dist_self S P).trans_lt hε⟩

variable (T : Ranks H) (A : InAmbient H D)

/-- The closure retains only actual distinguished subspaces. -/
def closure (T : Ranks H) (A : InAmbient H D) : Old V where
  has := fun P => H.alg.has P ∧ Approximated S D P
  full := ⟨H.alg.full,exact_point _ D.full⟩
  cap := by
    intro J _ P Q hp hq
    refine ⟨H.alg.cap hp.1 hq.1,?_⟩
    intro ε hε
    obtain ⟨p,hp',dp⟩ := hp.2 _ (half_pos hε)
    obtain ⟨q,hq',dq⟩ := hq.2 _ (half_pos hε)
    exact ⟨p ∩ q,D.cap hp' hq',
      (inter_both T hp.1 hq.1 (A hp') (A hq')).trans_lt (by linarith only [dp,dq])⟩
  sub := by
    intro I J _ _ f P hp
    refine ⟨H.alg.sub f hp.1,?_⟩
    intro ε hε
    obtain ⟨Q,hq,d⟩ := hp.2 ε hε
    exact ⟨_,D.sub f hq,(sub_dist T f hp.1 (A hq)).trans_lt d⟩
  drop := by
    intro I _ P hp
    refine ⟨H.alg.drop hp.1,?_⟩
    intro ε hε
    obtain ⟨Q,hq,d⟩ := hp.2 ε hε
    exact ⟨_,D.drop hq,(drop_dist T hp.1 (A hq)).trans_lt d⟩
  diag := ⟨H.alg.diag,exact_point _ D.diag⟩

theorem inside : InAmbient H (closure T A) := fun {_} [_] {_} h => h.1

lemma into [Fintype I] (h : D.has P) : (closure T A).has P :=
  ⟨A h,exact_point _ h⟩

theorem closed [Fintype I] (hp : H.alg.has P) (h : Approximated S (closure T A) P) :
    (closure T A).has P := by
  refine ⟨hp,?_⟩
  intro ε hε
  obtain ⟨Q,hq,dq⟩ := h _ (half_pos hε)
  obtain ⟨R,hr,dr⟩ := hq.2 _ (half_pos hε)
  exact ⟨R,hr,(triangle T hp hq.1 (A hr)).trans_lt (by linarith only [dq,dr])⟩

theorem dense (small : ∀ (J : Type) [Fintype J], {P : Set (J → V) | D.has P}.Countable) :
    ScalarTable.Dense S (closure T A) := by
  intro n
  let X := {P : Set (Sorts Unit n → V) | D.has P}
  let : Countable X := (small _).to_subtype
  let : Nonempty X := ⟨⟨univ,D.full⟩⟩
  obtain ⟨p,hp⟩ := exists_surjective_nat X
  refine ⟨fun i => (p i).val,fun i => into T A (p i).property,?_⟩
  intro P hP ε hε
  obtain ⟨Q,hQ,d⟩ := hP.2 ε hε
  obtain ⟨i,he⟩ := hp ⟨Q,hQ⟩
  exact ⟨i,by change ScalarTable.dist S P (p i).val < ε; rw [he]; exact d⟩

theorem linear (K : Type) [Field K] [Module K V] (l : WithLinear D K) :
    WithLinear (closure T A) K :=
  ⟨fun a => into T A (l.scalar a),into T A l.sum⟩

theorem keeps {X : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (h : Preserves D X) : Preserves (closure T A) X := by
  intro J _ P hp
  let a := act X J
  have ha : H.alg.has (plot a) := act_has hx
  have him := image_has ha hp.1
  have hi := H.alg.cap him hp.1
  have e : a '' P ∩ P = a '' P := by
    apply dist_zero T hi him
    by_contra! pos
    obtain ⟨Q,hq,d⟩ := hp.2 _ (show 0 < ScalarTable.dist S (a '' P ∩ P) (a '' P) / 3 by
      linarith only [pos])
    have him' := image_has ha (A hq)
    have hs : a '' Q ⊆ Q := image_subset_iff.mpr (h hq)
    have h₁ := inter_both T him hp.1 him' (A hq)
    rw [inter_eq_self_of_subset_left hs] at h₁
    have h₂ := triangle T hi him' him
    rw [dist_symm S (a '' Q) (a '' P)] at h₂
    linarith only [d,h₁,h₂,image_dist T ha hp.1 (A hq)]
  intro v hv
  have hmem : a v ∈ a '' P ∩ P := e.symm.subset (mem_image_of_mem a hv)
  exact hmem.2

/-- Preservation of the generating predicates passes to the finite syntax. -/
def invariant (X : V →+ V) : Old V where
  has := fun P => ∀ u ∈ P, X ∘ u ∈ P
  full := fun _ _ => mem_univ _
  cap := by
    intro I _ P Q hp hq v hv
    exact ⟨hp _ hv.1,hq _ hv.2⟩
  sub := by
    intro I J _ _ f P hp u hu
    have eq : plug (X ∘ u) 0 ∘ f = X ∘ (plug u 0 ∘ f) := by
      funext i
      cases hf : f i <;> simp [hf,plug]
    show plug (X ∘ u) 0 ∘ f ∈ P
    rw [eq]
    exact hp _ hu
  drop := by
    intro I _ P hp u hu
    obtain ⟨v,hv⟩ := hu
    have e : plug (X ∘ u) (X v) = X ∘ plug u v := by funext i; cases i <;> rfl
    exact ⟨X v,by rw [e]; exact hp _ hv⟩
  diag := fun _ h => congrArg X h

#print axioms closure
#print axioms closed
#print axioms dense
#print axioms keeps
#print axioms invariant

end Graviterra.ScalarClosed
end

end ScalarClosed

section ScalarGenerated

/-!
# Graviterra — generating a closed rational diagram

Adjoin addition and all rational scalars, take the finite relational
operations, then close in rank. This is the least such diagram. Keeping a
countable collection of generators suffices to keep the whole diagram
for any operator with an arithmetic graph.
-/

noncomputable section
namespace Graviterra.ScalarGenerated

open Set Function ScalarWitness ScalarMeets ScalarTerms ScalarTable ScalarSyntax Cardinal
variable {V : Type} [AddCommGroup V] [Module ℚ V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V}

variable (L : ListOf V)

def sorts : L.index ⊕ Option ℚ → Type
  | .inl a => L.sort a
  | .inr none => Option Bool
  | .inr (some _) => Bool

def expanded : ListOf V where
  index := L.index ⊕ Option ℚ
  sort := sorts L
  fin := by
    rintro (a|(_|q))
    · exact L.fin a
    · exact inferInstanceAs (Fintype (Option Bool))
    exact inferInstanceAs (Fintype Bool)
  pred := by
    rintro (a|(_|q))
    · exact L.pred a
    · exact {u : Option Bool → V | u (some false) + u (some true) = u none}
    exact ScalarTerms.graph (fun x : V => q • x)

lemma accepts (h : ∀ a, D.has (L.pred a)) (lin : WithLinear D ℚ) :
    ∀ a, D.has ((expanded L).pred a) := by
  rintro (a|(_|q))
  · exact h a
  · exact lin.sum
  exact lin.scalar q

lemma diagonal : {u : Bool → V | u false = u true} ∈ ScalarSyntax.finite (expanded L) Bool := by
  have hp : ScalarTerms.graph (fun x : V => (1 : ℚ) • x) ∈
      ScalarSyntax.finite (expanded L) Bool := pred_mem (expanded L) (.inr (some 1))
  simpa only [ScalarTerms.graph,one_smul] using hp

def fragment : Old V := diagram (expanded L) (diagonal L)

lemma basic (a : L.index) : (fragment L).has (L.pred a) :=
  pred_mem (expanded L) (.inl a)

theorem laws : WithLinear (fragment L) ℚ :=
  ⟨fun q => pred_mem (expanded L) (.inr (some q)),pred_mem (expanded L) (.inr none)⟩

structure Source (H : Ambient S) (L : ListOf V) : Prop where
  ranks : Ranks H
  linear : WithLinear H.alg ℚ
  entries : ∀ a, H.alg.has (L.pred a)

variable {L} (A : Source H L)

include A in
theorem inside : InAmbient H (fragment L) := by
  intro I _ P hp
  exact generated (expanded L) _ (accepts L A.entries A.linear) hp

def complete : Old V := ScalarClosed.closure A.ranks (inside A)

theorem incl : InAmbient H (complete A) := ScalarClosed.inside A.ranks (inside A)

theorem lin : WithLinear (complete A) ℚ :=
  ScalarClosed.linear _ _ _ (laws L)

theorem entry (a : L.index) : (complete A).has (L.pred a) :=
  ScalarClosed.into _ _ (basic L a)

theorem dense : ScalarTable.Dense S (complete A) :=
  ScalarClosed.dense _ _ (finite_countable (expanded L))

variable {I : Type} [Fintype I] {P : Set (I → V)}

theorem closed (h : H.alg.has P) (hP : ScalarClosed.Approximated S (complete A) P) :
    (complete A).has P := ScalarClosed.closed _ _ h hP

def Closed (H : Ambient S) (D : Old V) : Prop :=
  ∀ {J : Type} [Fintype J] {Q : Set (J → V)}, H.alg.has Q →
    ScalarClosed.Approximated S D Q → D.has Q

theorem least (cl : Closed H D) (l : WithLinear D ℚ) (en : ∀ a, D.has (L.pred a))
    (h : (complete A).has P) : D.has P := by
  apply cl h.1
  intro ε hε
  obtain ⟨Q,hq,d⟩ := h.2 ε hε
  exact ⟨Q,generated _ D (accepts L en l) hq,d⟩

theorem keeps {X : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (h : ∀ a, ∀ v ∈ L.pred a, X ∘ v ∈ L.pred a) : Preserves (complete A) X := by
  have hl : WithLinear (ScalarClosed.invariant X) ℚ := by
    constructor
    · intro q v hv
      exact (map_rat_smul X q (v false)).symm.trans (congrArg X hv)
    intro v hv
    exact (map_add X _ _).symm.trans (congrArg X hv)
  apply ScalarClosed.keeps _ _ hx
  intro J _ Q hq
  exact generated _ _ (accepts L h hl) hq

#print axioms laws
#print axioms complete
#print axioms dense
#print axioms least
#print axioms keeps

end Graviterra.ScalarGenerated
end

end ScalarGenerated

section ScalarDyadic

/-!
# Graviterra — the ordinary dyadic field by its inverse-limit definition

An integer is a compatible family of residues modulo the powers of two.
One nonzero residue at depth k gives a uniform divisor of 2^k at every
depth. This proves integrality of the limit and will give invertibility
of the arithmetic action. We take the field of fractions.
-/

noncomputable section
namespace Graviterra.Dyadic
open Function

abbrev Res (n : ℕ) := ZMod (2^n)

def reduce {m n : ℕ} (le : m ≤ n) : Res n →+* Res m :=
  ZMod.castHom (pow_dvd_pow 2 le) (Res m)

def ring : Subring (∀ n, Res n) where
  carrier := {x | ∀ m n (le : m ≤ n), reduce le (x n) = x m}
  zero_mem' := by intro m n le; exact map_zero _
  one_mem' := by intro m n le; exact map_one _
  add_mem' := by
    intro a b ha hb m n le
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (ha m n le) (hb m n le))
  neg_mem' := by
    intro a ha m n le
    exact (map_neg _ _).trans (congrArg Neg.neg (ha m n le))
  mul_mem' := by
    intro a b ha hb m n le
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (ha m n le) (hb m n le))

abbrev Int2 := ↥ring

def ev (n : ℕ) : Int2 →+* Res n where
  toFun x := x.val n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[ext] theorem ext {x y : Int2} (h : ∀ n, ev n x = ev n y) : x = y :=
  Subtype.ext (funext h)

theorem lift_val {m n : ℕ} (le : m ≤ n) (x : Int2) :
    ((ev n x).val : Res m) = ev m x := by
  have h : reduce le (ev n x) = ev m x := x.property m n le
  rw [← h, ← map_natCast (reduce le), ZMod.natCast_zmod_val]

theorem witness {x : Int2} (hx : x ≠ 0) : ∃ k, ev k x ≠ 0 := by
  by_contra! h
  exact hx (ext fun i => (h i).trans (map_zero _).symm)

/-- No compatibility between the cofactors at different depths is required. -/
theorem cofactor {x : Int2} {k : ℕ} (h : ev k x ≠ 0) (n : ℕ) :
    ∃ r : Res n, ev n x * r = ((2^k : ℕ) : Res n) := by
  let a := ev n x
  have hg : Nat.gcd a.val (2^n) ∣ 2^k := by
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right a.val (2^n))
    rw [he]
    apply pow_dvd_pow
    by_contra! hkj
    have hd : 2^k ∣ a.val :=
      dvd_trans (pow_dvd_pow 2 hkj.le) (he ▸ Nat.gcd_dvd_left a.val (2^n))
    apply h
    rw [← lift_val (hkj.le.trans hj) x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨d,hd⟩ := hg
  exact ⟨a⁻¹ * d,by
    change a * (a⁻¹ * ↑d) = _
    rw [← mul_assoc,ZMod.mul_inv_eq_gcd,← Nat.cast_mul,← hd]⟩

theorem torsion {x : Int2} (k : ℕ) (h : ∀ n, ((2^k : ℕ) : Res n) * ev n x = 0) :
    x = 0 := by
  apply ext
  intro m
  have hm := h (k + m)
  let a := (ev (k+m) x).val
  have hcast : ((2^k * a : ℕ) : Res (k+m)) = 0 := by
    rw [Nat.cast_mul, show (a : Res (k+m)) = ev (k+m) x from ZMod.natCast_zmod_val _]
    exact hm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rw [pow_add] at hd
  have ha : 2^m ∣ a := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : (0:ℕ)<2) k) hd
  rw [map_zero,← lift_val (Nat.le_add_left m k) x]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr ha

instance : CharZero Int2 := by
  refine ⟨?_⟩
  intro a b h
  let m := max a b + 1
  have hm : max a b < 2^m := (Nat.lt_succ_self _).trans_le (Nat.lt_two_pow_self : m < 2^m).le
  have e := congrArg (ev m) h
  rw [map_natCast,map_natCast] at e
  have hv := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt ((le_max_left _ _).trans_lt hm),
       ZMod.val_natCast_of_lt ((le_max_right _ _).trans_lt hm)] at hv

instance : Nontrivial Int2 := ⟨0,1,fun e => by
  have he := congrArg (ev 1) e
  rw [map_zero,map_one] at he
  exact (by decide : (0 : Res 1) ≠ 1) he⟩

instance : NoZeroDivisors Int2 := by
  refine ⟨?_⟩
  intro x y h
  apply or_iff_not_imp_left.mpr
  intro hx
  obtain ⟨k,hk⟩ := witness hx
  apply torsion k
  intro n
  obtain ⟨r,hr⟩ := cofactor hk n
  rw [← hr,mul_comm (ev n x),mul_assoc,← map_mul,h,map_zero,mul_zero]

instance : IsDomain Int2 := NoZeroDivisors.to_isDomain _

abbrev Field2 := FractionRing Int2

#print axioms cofactor
#print axioms torsion
#print axioms instIsDomainInt2

end Graviterra.Dyadic
end

end ScalarDyadic

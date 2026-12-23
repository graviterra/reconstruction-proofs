module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TetraStereo.Gaussian.Part01
public import TetraStereo.Gaussian.Part05
public import TetraStereo.Gaussian.Part06
public import TetraStereo.Gaussian.Part14
public import TetraStereo.Gaussian.Part20
public import TetraStereo.Gaussian.Part22
public import TetraStereo.Gaussian.Part24
public import TetraStereo.Gaussian.Part32

@[expose] public section

section ProbabilityMaskPositions

/-!
# Graviterra — partial transport and a second disjoint copy of selected rows
-/

noncomputable section
namespace Graviterra.ProbabilityMask

open MatrixSlots
variable {V : Type} [DecidableEq V] {A B : Finset V}

def move (e : A ≃ B) : Mask V := fun x => if h : x ∈ A then some (e ⟨x,h⟩).val else none

theorem follow (e : A ≃ B) (x : V) :
    ((move e x).bind (fun y => if y ∈ B then some y else none)).bind (move e.symm) =
      if x ∈ A then some x else none := by
  by_cases h : x ∈ A
  · have b := (e ⟨x,h⟩).property
    simp [move,h,b]
  simp [move,h]

omit [DecidableEq V] in
theorem match_card (h : A.card = B.card) : Nonempty (A ≃ B) :=
  ⟨Fintype.equivOfCardEq (by simpa using h)⟩

theorem duplicate [Fintype V] (h : A.card ≤ Aᶜ.card) :
    ∃ B, Disjoint A B ∧ A.card = B.card := by
  obtain ⟨B,hb,c⟩ := Finset.exists_subset_card_eq h
  exact ⟨B,Finset.disjoint_left.mpr fun x a b => Finset.mem_compl.mp (hb b) a,c.symm⟩

#print axioms move
#print axioms follow
#print axioms match_card
#print axioms duplicate

end Graviterra.ProbabilityMask
end

end ProbabilityMaskPositions

section ProbabilityMaskContent

/-!
# Graviterra — the restricted rank is a symmetric additive content
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {J : Type} [Fintype J]
  {P : Set (J → Space (gaussian I u hu))} {A B : Region}
local notation "S" => gaussian I u hu
local notation "op" => operation I u hu
local notation "π₀" => proj I u hu

def content (P : Set (J → Space S)) (A : Region) := rank (cut (π₀ A) P)

theorem bounded (hp : (ambient S).alg.has P) (A : Region) :
    0 ≤ content P A ∧ content P A ≤ rank P :=
  bounds hp (has _ _ _ A)

omit [Fintype J] in
theorem agree_content (P : Set (J → Space S)) (e : ∀ᶠ n in u, A n = B n) :
    content P A = content P B := by
  rw [content,content,agree I u hu e]

variable (hp : (ambient (gaussian I u hu)).alg.has P) (s : stable I u hu P)
include hp s

theorem add (h : ∀ n, Disjoint (A n) (B n)) :
    content P (fun n => A n ∪ B n) = content P A + content P B := by
  apply sum hp (has _ _ _ A) (has _ _ _ _) (s (fun n => MatrixSlots.select (B n)))
    (plus _ _ _ h)
  · exact inside _ _ _ (fun _ => Finset.subset_union_left)
  · exact over _ _ _ (fun _ => Finset.subset_union_right)
  exact outside _ _ _ h

theorem complement (A : Region) :
    content P (fun n => (A n)ᶜ) = rank P - content P A := by
  have h := add hp s (A := A) (B := fun n => (A n)ᶜ) (fun _ => disjoint_compl_right)
  have f : (fun n => A n ∪ (A n)ᶜ) = (fun _ => Finset.univ) := funext fun _ => by simp
  rw [f,content,top,unit] at h
  exact eq_sub_of_add_eq' h.symm

theorem comparison (h : ∀ n, (A n).card = (B n).card) : content P A ≤ content P B := by
  let e (n) := Classical.choice (match_card (h n))
  let l : Family := fun n => move (e n)
  let r : Family := fun n => move (e n).symm
  apply compare hp (has _ _ _ _) (has _ _ _ _) (graph _ _ _ l) (s r)
  rw [proj,proj,operation_mul,operation_mul]
  congr 1
  funext n p
  exact (follow (e n) p).symm

theorem symmetric (h : ∀ n, (A n).card = (B n).card) : content P A = content P B :=
  le_antisymm (comparison hp s h) (comparison hp s (fun n => (h n).symm))

#print axioms bounded
#print axioms agree_content
#print axioms add
#print axioms complement
#print axioms comparison
#print axioms symmetric

end Graviterra.ProbabilityMask
end

end ProbabilityMaskContent

section ProbabilityMaskBalance

/-!
# Graviterra — proportionality from duplicating a smaller part

Two bounded weights agree after normalization if either each part or its
complement can be doubled simultaneously in both weights.
-/

noncomputable section
namespace Graviterra.ProbabilityMask

variable {A : Type} {r s : A → ℝ} {m : ℝ}

theorem balance (hm : 0 ≤ m)
    (hr : ∀ x, 0 ≤ r x ∧ r x ≤ m) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1)
    (double : ∀ x, ∃ y, (r y = 2*r x ∧ s y = 2*s x) ∨
      (r y = 2*(m-r x) ∧ s y = 2*(1-s x))) (x : A) :
    r x = s x * m := by
  let error (x : A) := |r x - s x * m|
  let d := sSup (Set.range error)
  have b : BddAbove (Set.range error) := by
    refine ⟨m,?_⟩
    rintro _ ⟨y,rfl⟩
    have h := mul_le_of_le_one_left hm (hs y).2
    exact abs_le.mpr ⟨by linarith only [h,(hr y).1],
      by linarith only [(hr y).2,mul_nonneg (hs y).1 hm]⟩
  have bound (y : A) : error y ≤ d := le_csSup b (Set.mem_range_self _)
  have half : d ≤ d/2 := by
    refine csSup_le ⟨error x,Set.mem_range_self _⟩ ?_
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,ee⟩ := double y
    have eq : error z = 2*error y := by
      unfold error
      rcases ee with e|e
      · rw [e.1,e.2,show 2*r y - 2*s y*m = 2*(r y-s y*m) by ring,
          abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [e.1,e.2,show 2*(m-r y) - 2*(1-s y)*m = -(2*(r y-s y*m)) by ring,
        abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [eq,bound z]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ((bound x).trans (by linarith only [half]))
    (abs_nonneg _)))

#print axioms balance

end Graviterra.ProbabilityMask
end

end ProbabilityMaskBalance

section ProbabilityMaskScaling

/-!
# Graviterra — exact rank inside any predicate stable under prefix operations

The proportion depends only on the moving set of rows. Its value on
the whole unary space gives its value on every finite-arity predicate.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter ScalarTable
open scoped Topology

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → Space (gaussian I u hu))} {Q : Set (K → Space (gaussian I u hu))}
  {A : Region}
  (hp : (ambient (gaussian I u hu)).alg.has P) (s : stable I u hu P)
  (hq : (ambient (gaussian I u hu)).alg.has Q) (t : stable I u hu Q)
local notation "S" => gaussian I u hu
local notation "π₀" => proj I u hu

include hp s hq t in
theorem twice (h : ∀ᶠ n in u, (A n).card ≤ (A n)ᶜ.card) :
    ∃ B, content P B = 2 * content P A ∧ content Q B = 2 * content Q A := by
  let C : Region := fun n => if (A n).card ≤ (A n)ᶜ.card then A n else ∅
  have e : ∀ᶠ n in u, C n = A n := h.mono (fun n b => ite_eq_left b)
  have d (n) : (C n).card ≤ (C n)ᶜ.card := by
    unfold C
    split
    · assumption
    simp
  choose F dis eq using fun n => duplicate (d n)
  refine ⟨fun n => C n ∪ F n,?_,?_⟩
  · rw [add hp s dis,← symmetric hp s eq,agree_content P e,two_mul]
  rw [add hq t dis,← symmetric hq t eq,agree_content Q e,two_mul]

include hp s hq t in
theorem normalize (one : rank Q = 1) (A : Region) : content P A = content Q A * rank P := by
  refine balance (nonneg (ranks _) hp) (bounded hp) (fun B => ?_) ?_ A
  · simpa only [one] using bounded hq B
  intro B
  have d : (∀ᶠ n in u, (B n).card ≤ (B n)ᶜ.card) ∨ (∀ᶠ n in u, (B n)ᶜ.card ≤ (B n).card) :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  rcases d with h|h
  · obtain ⟨C,a,b⟩ := twice hp s hq t h
    exact ⟨C,Or.inl ⟨a,b⟩⟩
  obtain ⟨C,a,b⟩ := twice hp s hq t (A := fun n => (B n)ᶜ) (by simpa using h)
  refine ⟨C,Or.inr ⟨?_,?_⟩⟩
  · rw [a,complement hp s]
    rfl
  rw [b,complement hq t,one]

theorem base (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (A : Region) :
    content (univ : Set (Unit → Space (gaussian I u hu))) A =
      weight (Set.range (proj I u hu A)) := by
  unfold content weight
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨v,_,rfl⟩
    exact ⟨v (),rfl⟩
  rintro v ⟨x,h⟩
  exact ⟨fun _ => x,mem_univ _,funext fun _ => h⟩

include hp s in
theorem scaled (A : Region) : content P A = weight (Set.range (π₀ A)) * rank P := by
  rw [← base]
  refine normalize hp s (ambient S).alg.full (fun _ _ _ => mem_univ _) ?_ A
  have a : rank (univ : Set (Unit → Space S)) = Fintype.card Unit := (ranks S).whole
  simpa using a

include hp s in
theorem limit {a : ℝ} (e : Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) (along S) (𝓝 a)) :
    content P A = a * rank P := by
  rw [scaled hp s]
  exact congrArg (· * rank P) (tendsto_nhds_unique (operation_rank I u hu A) e)

#print axioms twice
#print axioms normalize
#print axioms base
#print axioms scaled
#print axioms limit

end Graviterra.ProbabilityMask
end

end ProbabilityMaskScaling

section ProbabilityMaskPortions

/-!
# Graviterra — simultaneous choice of two arbitrary real proportions

At depth N reserve floor(2^N a) and floor(2^N b) different rows.
The same moving partition gives the indicated proportions in every
finite arity for every free ultrafilter on the stages.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter
open scoped Topology

variable {a b : ℝ} {A B : Region}

def share (A : Region) (r : ℝ) :=
  Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) atTop (𝓝 r)

def count (r : ℝ) (n : ℕ) := ⌊(2:ℝ)^(depth n) * r⌋₊

structure Partition (A B : Region) (a b : ℝ) : Prop where
  dis : ∀ n, Disjoint (A n) (B n)
  first : share A a
  second : share B b
  a_pos : 0 ≤ a
  b_pos : 0 ≤ b
  rest : 0 ≤ 1-a-b

theorem fits (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) (n : ℕ) :
    count a n + count b n ≤ Fintype.card (Bits (depth n)) := by
  rw [bits_card]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  refine (add_le_add (Nat.floor_le (mul_nonneg (by positivity) ha))
    (Nat.floor_le (mul_nonneg (by positivity) hb))).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right (by positivity) h

theorem portion (ha : 0 ≤ a) (e : ∀ n, (A n).card = count a n) : share A a := by
  have t : Tendsto (fun n => 1 / (2:ℝ)^(depth n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp
        (tendsto_add_atTop_nat 1))
  have l := (tendsto_const_nhds (x := a)).sub t
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    rw [e,count,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity),mul_comm]
    exact sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le
  intro n
  dsimp only
  rw [e,count,div_le_iff₀ (by positivity),mul_comm a]
  exact Nat.floor_le (mul_nonneg (by positivity) ha)

theorem realize (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b ≤ 1) : ∃ A B, Partition A B a b := by
  have f := fits ha hb h
  have d (n : ℕ) : count a n ≤ (Finset.univ : Finset (Bits (depth n))).card := by
    rw [Finset.card_univ]
    exact le_trans (Nat.le_add_right _ _) (f n)
  choose A _ e using fun n => Finset.exists_subset_card_eq (d n)
  have g (n) : count b n ≤ (A n)ᶜ.card := by
    rw [Finset.card_compl,e]
    exact Nat.le_sub_of_add_le (by rw [add_comm]; exact f n)
  choose B k t using fun n => Finset.exists_subset_card_eq (g n)
  exact ⟨A,B,fun n => Finset.disjoint_left.mpr fun _ i j => Finset.mem_compl.mp (k n j) i,
    portion ha e,portion hb t,ha,hb,by linarith only [h]⟩

theorem share.scales (q : share A a) {I J : Type} [Fintype I] [Nonempty I]
    {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ atTop} [Fintype J]
    {P : Set (J → Space (gaussian I u hu))}
    (hp : (ambient (gaussian I u hu)).alg.has P) (s : stable I u hu P) :
    content P A = a * rank P :=
  limit hp s (q.mono_left hu)

#print axioms fits
#print axioms portion
#print axioms realize
#print axioms share.scales

end Graviterra.ProbabilityMask
end

end ProbabilityMaskPortions

section ProbabilityMaskMix

/-!
# Graviterra — mixing three operators on the same Gaussian space

Only the prefix indices change. The old diagram and the given ultrafilter
remain fixed throughout the construction.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter ScalarTable ScalarTerms
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a b : ℝ} {A B : Region}
  {X Y Z : AddMonoid.End (Space (gaussian I u hu))}
  {D : Old (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "op" => operation I u hu
local notation "π₀" => proj I u hu

def rest (A B : Region) : Region := fun n => (A n ∪ B n)ᶜ

def uniform (X : AddMonoid.End (Space S)) := ∀ f, Commute X (op f)

def mix (A B : Region) (X Y Z : AddMonoid.End (Space S)) :=
  X * π₀ A + Y * π₀ B + Z * π₀ (rest A B)

theorem has_sum (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    (ambient S).alg.has (ScalarTerms.graph (X + Y)) := by
  let C : Bool → AddMonoid.End (Space S) := fun i => if i then X else Y
  have h : ∀ i, (ambient S).alg.has (ScalarTerms.graph (C i)) := by
    rintro (_|_)
    · exact hy
    exact hx
  have q := OrbitTest.graph_sum (ranks S) h
  rw [Fintype.sum_bool] at q
  exact q

theorem evaluation (A B : Region) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (hz : (ambient S).alg.has (ScalarTerms.graph Z)) :
    (ambient S).alg.has (ScalarTerms.graph (mix A B X Y Z)) :=
  has_sum (has_sum (OrbitTest.graph_mul hx (has _ _ _ _))
    (OrbitTest.graph_mul hy (has _ _ _ _))) (OrbitTest.graph_mul hz (has _ _ _ _))

theorem keeps (A B : Region) (hd : InAmbient (ambient S) D)
    (h : ∀ f, Preserves D (op f)) (x : Preserves D X) (y : Preserves D Y) (z : Preserves D Z) :
    Preserves D (mix A B X Y Z) := by
  intro J _ P hp v hv
  have add' {w l : J → Space S} (hw : w ∈ P) (hl : l ∈ P) : w+l ∈ P := by
    have b := (ambient S).diff (hd hp) hw ((ambient S).diff (hd hp) ((ambient S).zero (hd hp)) hl)
    rwa [zero_sub,sub_neg_eq_add] at b
  have c (C : Region) : π₀ C ∘ v ∈ P := h _ hp _ hv
  exact add' (add' (x hp _ (c A)) (y hp _ (c B))) (z hp _ (c (rest A B)))

theorem complement_proj (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (A : Region) :
    proj I u hu A + proj I u hu (fun n => (A n)ᶜ) = 1 := by
  rw [← plus I u hu (A := A) (B := fun n => (A n)ᶜ) (fun _ => disjoint_compl_right),
    show (fun n => A n ∪ (A n)ᶜ) = (fun _ => Finset.univ) from funext fun _ => by simp,top]

theorem total (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
    (hu : (u : Filter ℕ) ≤ atTop) (d : ∀ n, Disjoint (A n) (B n)) :
    proj I u hu A + proj I u hu B + proj I u hu (rest A B) = 1 := by
  rw [← plus I u hu d]
  exact complement_proj _ _ _ _

theorem left_rest (A B : Region) (n : ℕ) : Disjoint (A n) (rest A B n) :=
  Finset.disjoint_left.mpr fun _ h k => Finset.mem_compl.mp k (Finset.mem_union_left _ h)

theorem right_rest (A B : Region) (n : ℕ) : Disjoint (B n) (rest A B n) :=
  Finset.disjoint_left.mpr fun _ h k => Finset.mem_compl.mp k (Finset.mem_union_right _ h)

private theorem on_part {R : Type} [Ring R] (x y z p q r t : R) :
    (x*p+y*q+z*r)*t = x*(p*t)+y*(q*t)+z*(r*t) := by
  rw [add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]

private theorem on_first {R : Type} [Ring R] (x y z p : R) :
    x*p+y*0+z*0 = x*p := by simp

private theorem on_second {R : Type} [Ring R] (x y z p : R) :
    x*0+y*p+z*0 = y*p := by simp

private theorem on_third {R : Type} [Ring R] (x y z p : R) :
    x*0+y*0+z*p = z*p := by simp

variable (d : ∀ n, Disjoint (A n) (B n))
include d

theorem restrict_left (X Y Z : AddMonoid.End (Space S)) :
    mix A B X Y Z * π₀ A = X * π₀ A := by
  refine (on_part X Y Z (π₀ A) (π₀ B) (π₀ (rest A B)) (π₀ A)).trans ?_
  rw [inside I u hu (A := A) (B := A) (fun _ => Finset.Subset.refl _),
    outside I u hu (fun n => (d n).symm),outside I u hu (fun n => (left_rest A B n).symm),
    on_first]

theorem restrict_middle (X Y Z : AddMonoid.End (Space S)) :
    mix A B X Y Z * π₀ B = Y * π₀ B := by
  refine (on_part X Y Z (π₀ A) (π₀ B) (π₀ (rest A B)) (π₀ B)).trans ?_
  rw [inside I u hu (A := B) (B := B) (fun _ => Finset.Subset.refl _),
    outside I u hu d,outside I u hu (fun n => (right_rest A B n).symm)]
  exact on_second X Y Z (π₀ B)

omit d in
theorem restrict_right (A B : Region) (X Y Z : AddMonoid.End (Space S)) :
    mix A B X Y Z * π₀ (rest A B) = Z * π₀ (rest A B) := by
  refine (on_part X Y Z (π₀ A) (π₀ B) (π₀ (rest A B)) (π₀ (rest A B))).trans ?_
  rw [inside I u hu (A := rest A B) (B := rest A B) (fun _ => Finset.Subset.refl _),
    outside I u hu (left_rest A B),outside I u hu (right_rest A B)]
  exact on_third X Y Z (π₀ (rest A B))

#print axioms has_sum
#print axioms evaluation
#print axioms keeps
#print axioms complement_proj
#print axioms total
#print axioms restrict_left
#print axioms restrict_middle
#print axioms restrict_right

end Graviterra.ProbabilityMask
end

end ProbabilityMaskMix

section ProbabilityMaskInvertible

/-!
# Graviterra — the operator on a moving partition is invertible

Bijectivity of the three actions suffices. In each part both the
equation and its solutions restrict using the corresponding projection.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear MatrixSlots Filter
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {A B C : Region}
  {X Y Z : AddMonoid.End (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "π₀" => proj I u hu

theorem projections (A B : Region) : Commute (π₀ A) (π₀ B) := by
  change π₀ A * π₀ B = π₀ B * π₀ A
  rw [proj,proj,operation_mul,operation_mul]
  congr 1
  funext n p
  by_cases a : p ∈ A n <;> by_cases b : p ∈ B n <;> simp [MatrixSlots.select,a,b]

theorem uniform.commutes (x : uniform X) (A : Region) : Commute X (π₀ A) := x _

private theorem combine {R : Type} [Ring R] {f g h p q r t : R}
    (x : Commute f t) (y : Commute g t) (z : Commute h t)
    (a : Commute p t) (b : Commute q t) (c : Commute r t) :
    Commute (f*p + g*q + h*r) t :=
  ((x.mul_left a).add_left (y.mul_left b)).add_left (z.mul_left c)

variable (x : uniform X) (y : uniform Y) (z : uniform Z)
include x y z

theorem diagonal (A B C : Region) : Commute (mix A B X Y Z) (π₀ C) :=
  @combine (AddMonoid.End (Space S)) _ X Y Z (π₀ A) (π₀ B) (π₀ (rest A B)) (π₀ C)
    (x.commutes C) (y.commutes C) (z.commutes C)
    (projections A C) (projections B C) (projections (rest A B) C)

variable (d : ∀ n, Disjoint (A n) (B n))
include d

omit x y z in
theorem recover (v : Space S) : π₀ A v + π₀ B v + π₀ (rest A B) v = v :=
  DFunLike.congr_fun (total I u hu d) v

local notation "M" => mix A B X Y Z

theorem bijective (hx : Bijective X) (hy : Bijective Y) (hz : Bijective Z) :
    Bijective (mix A B X Y Z) := by
  constructor
  · intro v w e
    have step {T : AddMonoid.End (Space S)} (h : Injective T) (C : Region)
        (c : M * π₀ C = T * π₀ C) : π₀ C v = π₀ C w := by
      apply h
      have f := (diagonal x y z A B C).eq.symm.trans c
      exact (DFunLike.congr_fun f v).symm.trans
        ((congrArg (π₀ C) e).trans (DFunLike.congr_fun f w))
    refine (recover d v).symm.trans (Eq.trans ?_ (recover d w))
    rw [step hx.1 A (restrict_left d X Y Z),step hy.1 B (restrict_middle d X Y Z),
      step hz.1 (rest A B) (restrict_right A B X Y Z)]
  intro v
  obtain ⟨r,hr⟩ := hx.2 v
  obtain ⟨s,hs⟩ := hy.2 v
  obtain ⟨t,ht⟩ := hz.2 v
  refine ⟨π₀ A r + π₀ B s + π₀ (rest A B) t,?_⟩
  have a := (restrict_left d X Y Z).trans (x.commutes A).eq
  have b := (restrict_middle d X Y Z).trans (y.commutes B).eq
  have c := (restrict_right A B X Y Z).trans (z.commutes (rest A B)).eq
  rw [map_add,map_add]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    ((DFunLike.congr_fun a r).trans (congrArg (π₀ A) hr))
    ((DFunLike.congr_fun b s).trans (congrArg (π₀ B) hs)))
    ((DFunLike.congr_fun c t).trans (congrArg (π₀ (rest A B)) ht))).trans (recover d v)

#print axioms projections
#print axioms uniform.commutes
#print axioms diagonal
#print axioms recover
#print axioms bijective

end Graviterra.ProbabilityMask
end

end ProbabilityMaskInvertible

section ProbabilityMaskKernel

/-!
# Graviterra — restriction of experiment kernels to moving sets of rows
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms ScalarChain
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a b : ℝ} {A B C : Region}
  {X Y T : AddMonoid.End (Space (gaussian I u hu))}
  {J K : Type} [Fintype J] [Fintype K] {P : Set (J → Space (gaussian I u hu))}
  (i o : K → J)
local notation "S" => gaussian I u hu
local notation "π₀" => proj I u hu

omit [Fintype J] [Fintype K] in
theorem send (s : ∀ v ∈ P, T ∘ v ∈ P) (g : Y*T = T*X) :
    ∀ v ∈ part (residual i o X) P, T ∘ v ∈ part (residual i o Y) P := by
  intro v hv
  refine ⟨s _ hv.1,(res_zero _ _ _ _).mpr ?_⟩
  exact fun k => (congrArg T ((res_zero _ _ _ _).mp hv.2 k)).trans
    (DFunLike.congr_fun g _).symm

omit [Fintype J] [Fintype K] in
theorem invariant (s : stable I u hu P) (x : uniform X) :
    stable I u hu (part (residual i o X) P) :=
  fun f => send i o (s f) (x f).eq

omit [Fintype J] [Fintype K] in
theorem restrict (s : stable I u hu P) (g : Y*π₀ C = π₀ C*X) :
    cut (π₀ C) (part (residual i o X) P) ⊆ cut (π₀ C) (part (residual i o Y) P) := by
  rintro _ ⟨v,hv,rfl⟩
  have e := inside I u hu (A := C) (B := C) (fun _ => Finset.Subset.refl _)
  exact ⟨_,send i o (T := π₀ C) (s _) g _ hv,funext fun _ => DFunLike.congr_fun e _⟩

omit [Fintype J] [Fintype K] in
theorem replace (s : stable I u hu P) (g : X*π₀ C = Y*π₀ C)
    (x : Commute X (π₀ C)) (y : uniform Y) :
    content (part (residual i o X) P) C = content (part (residual i o Y) P) C :=
  congrArg rank (Subset.antisymm (restrict i o s (g.symm.trans x.eq))
    (restrict i o s (g.trans (y.commutes C).eq)))

theorem remaining (hp : (ambient S).alg.has P) (s : stable I u hu P)
    (d : Partition A B a b) : content P (rest A B) = (1-a-b) * rank P := by
  unfold rest
  rw [complement hp s,add hp s d.dis,d.first.scales hp s,d.second.scales hp s]
  ring

theorem split (hp : (ambient S).alg.has P)
    (s : ∀ C, ∀ v ∈ P, π₀ C ∘ v ∈ P) (d : ∀ n, Disjoint (A n) (B n)) :
    rank P = content P A + content P B + content P (rest A B) := by
  have h {C F : Region} (dis : ∀ n, Disjoint (C n) (F n)) :
      content P (fun n => C n ∪ F n) = content P C + content P F :=
    sum hp (has _ _ _ C) (has _ _ _ _) (s F) (plus _ _ _ dis)
      (inside _ _ _ (fun _ => Finset.subset_union_left))
      (over _ _ _ (fun _ => Finset.subset_union_right)) (outside _ _ _ dis)
  rw [← h d,← h (C := fun n => A n ∪ B n) (F := rest A B) (fun _ => disjoint_compl_right),
    show (fun n => A n ∪ B n ∪ rest A B n) = (fun _ => Finset.univ) from
      funext fun n => Finset.union_compl (A n ∪ B n),content,top,unit]

#print axioms send
#print axioms invariant
#print axioms restrict
#print axioms replace
#print axioms remaining
#print axioms split

end Graviterra.ProbabilityMask
end

end ProbabilityMaskKernel

section ProbabilityMaskScores

/-!
# Graviterra — the exact convex combination of all projected observations

An experiment may use any finite number of equations, arbitrary auxiliary
variables and any output coordinates. The same proportions apply throughout.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms ScalarChain ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a b : ℝ} {A B : Region}
  {X Y Z : AddMonoid.End (Space (gaussian I u hu))}
  {J K L : Type} [Fintype J] [Fintype K] [Fintype L] {P : Set (J → Space (gaussian I u hu))}
  (i o : K → J) (k : L → J)
  (d : Partition A B a b) (x : uniform X) (y : uniform Y) (z : uniform Z)
  (hx : (ambient (gaussian I u hu)).alg.has (ScalarTerms.graph X))
  (hy : (ambient (gaussian I u hu)).alg.has (ScalarTerms.graph Y))
  (hz : (ambient (gaussian I u hu)).alg.has (ScalarTerms.graph Z))
local notation "S" => gaussian I u hu
local notation "M" => mix A B X Y Z
local notation "π₀" => proj I u hu

include d x y z hx hy hz

theorem kernel (hp : (ambient S).alg.has P) (s : stable I u hu P) :
    rank (part (residual i o M) P) =
      a * rank (part (residual i o X) P) + b * rank (part (residual i o Y) P) +
        (1-a-b) * rank (part (residual i o Z) P) := by
  have g (C : Region) : ∀ v ∈ part (residual i o M) P, π₀ C ∘ v ∈ part (residual i o M) P :=
    send i o (T := π₀ C) (s _) (diagonal x y z A B C).eq
  have h := part_has (graph_residual i o (evaluation A B hx hy hz)) hp
  rw [split h g d.dis,
    replace i o s (restrict_left d.dis X Y Z) (diagonal x y z A B A) x,
    replace i o s (restrict_middle d.dis X Y Z) (diagonal x y z A B B) y,
    replace i o s (restrict_right A B X Y Z) (diagonal x y z A B _) z,
    d.first.scales (part_has (graph_residual i o hx) hp) (invariant i o s x),
    d.second.scales (part_has (graph_residual i o hy) hp) (invariant i o s y),
    remaining (part_has (graph_residual i o hz) hp) (invariant i o s z) d]

theorem scores (hp : (ambient S).alg.has P) (s : stable I u hu P) :
    score (ranked S) P i o k M =
      a * score (ranked S) P i o k X + b * score (ranked S) P i o k Y +
        (1-a-b) * score (ranked S) P i o k Z := by
  have g : stable I u hu (part (ScalarTable.select k) P) := by
    intro f v hv
    refine ⟨s f v hv.1,funext fun j => ?_⟩
    have e : v (k j) = 0 := congrFun hv.2 j
    change MatrixSlots.operation I u hu f (v (k j)) = 0
    erw [e,AddMonoidHom.map_zero]
  have h := kernel i o d x y z hx hy hz hp s
  have b' := kernel i o d x y z hx hy hz (part_has (select_has _ k) hp) g
  rw [ScalarIteration.projected i o k hp (evaluation A B hx hy hz),
    ScalarIteration.projected i o k hp hx,ScalarIteration.projected i o k hp hy,
    ScalarIteration.projected i o k hp hz,b'] at h
  linarith only [h]

#print axioms kernel
#print axioms scores

end Graviterra.ProbabilityMask
end

end ProbabilityMaskScores

section ProbabilityMaskVisible

/-!
# Graviterra — arbitrary real mixtures with two named operators

The old operators commute with every prefix selector because the
selectors preserve their graphs. The third operator need only commute
with those selectors and avoid all old quotient predictions.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms ScalarChain ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a b : ℝ} {A B : Region}
  {X Y U : AddMonoid.End (Space (gaussian I u hu))}
  {D : Old (Space (gaussian I u hu))}
local notation "S" => gaussian I u hu
local notation "op" => MatrixSlots.operation I u hu

theorem visible (keep : ∀ f, Preserves D (op f)) (hx : D.has (ScalarTerms.graph X)) :
    uniform X := by
  intro f
  apply AddMonoidHom.ext
  intro v
  exact keep f hx (ScalarLift.pair v (X v)) rfl

theorem realizes (hd : InAmbient (ambient S) D) (keep : ∀ f, Preserves D (op f))
    (hx : D.has (ScalarTerms.graph X)) (hy : D.has (ScalarTerms.graph Y))
    (kx : Preserves D X) (ky : Preserves D Y) (apart : ∀ v, X v = Y v → v = 0)
    (hu' : Admissible D U) (z : uniform U) (d : Partition A B a b) :
    Mixture D X Y U (mix A B X Y U) a b :=
  ⟨hx,hy,apart,kx,ky,hu',evaluation _ _ (hd hx) (hd hy) hu'.graph,d.a_pos,d.b_pos,d.rest,
    fun hp => kernel prev next d (visible keep hx) (visible keep hy) z
      (hd hx) (hd hy) hu'.graph (hd hp) (fun f => keep f hp)⟩

local notation "𝟙" => AddMonoidHom.id (Space S)
local notation "𝟚" => Gaussian.Cycle.twice (Space S)

def action (A B : Region) (U : AddMonoid.End (Space S)) := mix A B 𝟙 𝟚 U

theorem double_bijective {V : Type} [AddCommGroup V] [Module ℚ V] :
    Bijective (Gaussian.Cycle.twice V) :=
  Gaussian.Cycle.scale_projection (AddMonoidHom.id V) (fun _ => rfl)

theorem double_stable (hd : InAmbient (ambient S) D) : Preserves D 𝟚 := by
  intro J _ P hp v hv
  have a := hd hp
  have h := (ambient S).diff a hv ((ambient S).diff a ((ambient S).zero a) hv)
  rw [zero_sub,sub_neg_eq_add] at h
  exact h

theorem separated {V : Type} [AddCommGroup V] (x : V)
    (e : AddMonoidHom.id V x = Gaussian.Cycle.twice V x) : x = 0 := by
  have h : x+0 = x+x := (add_zero _).trans e
  exact (add_left_cancel h).symm

theorem preserving (hd : InAmbient (ambient S) D) (keep : ∀ f, Preserves D (op f))
    (gen : Admissible D U) (A B : Region) : Preserves D (action A B U) :=
  keeps (X := 𝟙) (Y := 𝟚) (Z := U) A B hd keep (fun _ _ h => h) (double_stable hd) gen.keep

theorem observations (hd : InAmbient (ambient S) D) (keep : ∀ f, Preserves D (op f))
    (q : Mixture D X Y U (mix A B X Y U) a b) (z : uniform U) (d : Partition A B a b)
    {J K L : Type} [Fintype J] [Fintype K] [Fintype L]
    {P : Set (J → Space S)} (p : D.has P) (i o : K → J) (k : L → J) :
    score (ranked S) P i o k (mix A B X Y U) =
      a * score (ranked S) P i o k X + b * score (ranked S) P i o k Y +
        (1-a-b) * score (ranked S) P i o k U :=
  scores i o k d (visible keep q.first) (visible keep q.second)
    z (hd q.first) (hd q.second) q.generic.graph (hd p) (fun f => keep f p)

variable [Module ℚ (Space (gaussian I u hu))]
  (hd : InAmbient (ambient (gaussian I u hu)) D) (l : WithLinear D ℚ)
  (keep : ∀ f, Preserves D (MatrixSlots.operation I u hu f))
  (gen : Admissible D U) (z : uniform U) (d : Partition A B a b)
include hd l keep gen z d

theorem experiment : Mixture D 𝟙 𝟚 U (action A B U) a b :=
  realizes hd keep D.diag (Gaussian.Cycle.twice_old l) (fun _ _ h => h)
    (double_stable hd) separated gen z d

omit hd gen in
theorem invertible (bU : Bijective U) : Bijective (action A B U) :=
  bijective (visible (X := 𝟙) keep D.diag) (visible keep (Gaussian.Cycle.twice_old l))
    z d.dis bijective_id double_bijective bU


#print axioms visible
#print axioms realizes
#print axioms double_bijective
#print axioms double_stable
#print axioms separated
#print axioms experiment
#print axioms invertible
#print axioms preserving
#print axioms observations

end Graviterra.ProbabilityMask
end

end ProbabilityMaskVisible

section ScalarRealWindow

/-!
# Graviterra — both simultaneous extremizers live on the same twelve copies

The bracket bounds every eligible marked system with these integer samples.
One pair of invertible, vector-conjugate Gaussian operators attains both
bounding functions globally. The largest discrepancy is 1/5 at 12/5.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Hat ScalarTerms ScalarTable ScalarChain RealDegree.Bracket
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (l : WithLinear D ℚ) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (hu : Admissible D U)
include hd cl l hx keep hu

theorem rate_from_three (two : potential D X 1 = 0) (mid : potential D X 2 = 1/2)
    (four : potential D X 3 = 4/3) : ScalarIteration.rate D X ∈ Icc (5/12:ℝ) (1/2) := by
  have a := (integer hd cl hx keep l 1).trans two
  have b := (integer hd cl hx keep l 2).trans mid
  have c := (integer hd cl hx keep l 3).trans four
  norm_num at a b c
  exact RealDegree.Bracket.rate (profile hd cl keep) a b c (cutoff hd cl hx keep l hu)

theorem bracket (h : potential D X = grid) :
    ScalarIteration.rate D X ∈ Icc (5/12:ℝ) (1/2) ∧
    ∀ x, RealDegree.Bracket.low x ≤ curve D X x ∧ curve D X x ≤ high x :=
  forced (profile hd cl keep) (fun n => (integer hd cl hx keep l n).trans (congrFun h n))
    (cutoff hd cl hx keep l hu)

#print axioms rate_from_three
#print axioms bracket

end Graviterra.ScalarIteration.History

namespace Graviterra.Gaussian.Cycle.Twelve

open Set Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration ScalarIteration.History
  RealDegree.Bracket
variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
local notation "D" => shared 11 u hu
local notation "X₁" => tripleAction u hu a₁ b₁
local notation "X₂" => tripleAction u hu a₂ b₂

variable [Module ℚ (V (Copies 11) u hu)]

theorem extremes : curve D X₁ = RealDegree.Bracket.low ∧ curve D X₂ = high := by
  let h := raw 11 u hu
  constructor
  · funext q
    rcases le_total q 1 with b|b
    · rw [vanish («D» := D) h.inside h.closed (triple_keep 11 u hu a₁ b₁) q b,RealDegree.Bracket.low,
        max_eq_right (by linarith only [b] : q*(5/6)-2 ≤ 0)]
    rw [(concrete 11 u hu a₁ b₁ apart₁).real_formula («D» := D) h.inside h.closed h.linear
      (triple_keep 11 u hu a₁ b₁) b,a₁_value,b₁_value,RealDegree.Bracket.low]
    rcases le_total (q*(5/12)-1) 0 with c|c
    · rw [max_eq_right c,max_eq_right (by linarith only [c] : q*(5/6)-2 ≤ 0),zero_add]
    rw [max_eq_left c,max_eq_left (by linarith only [c] : 0 ≤ q*(5/6)-2)]
    ring
  funext q
  rcases le_total q 1 with b|b
  · rw [vanish («D» := D) h.inside h.closed (triple_keep 11 u hu a₂ b₂) q b,high,
      max_eq_right (by linarith only [b] : q*(1/2)-1 ≤ 0),
      max_eq_right (by linarith only [b] : q*(1/3)-1 ≤ 0),zero_add]
  rw [(concrete 11 u hu a₂ b₂ apart₂).real_formula («D» := D) h.inside h.closed h.linear
    (triple_keep 11 u hu a₂ b₂) b,a₂_value,b₂_value,high]

theorem full_grid : potential D X₁ = grid ∧ potential D X₂ = grid := by
  let h := raw 11 u hu
  rw [← identical u hu]
  have e : potential D X₁ = grid := by
    funext n
    rw [← integer («D» := D) h.inside h.closed (triple_graph u hu a₁ b₁)
      (triple_keep 11 u hu a₁ b₁) h.linear,(extremes u hu).1,grid]
  exact ⟨e,e⟩

theorem gap (q : ℝ) :
    curve D X₂ q - curve D X₁ q ≤ 1/5 ∧ (curve D X₂ q - curve D X₁ q = 1/5 ↔ q = 12/5) := by
  rw [(extremes u hu).1,(extremes u hu).2]
  exact widest q

#print axioms extremes
#print axioms full_grid
#print axioms gap

end Graviterra.Gaussian.Cycle.Twelve
end

end ScalarRealWindow

section ProbabilityMaskRange

/-!
# Graviterra — an exactly parametrized family of Gaussian experiments

For every parameter in [5/12,1/2] the family gives the same integer
samples, the indicated prediction rate, and an explicit real degree law.
All the old tests and all their ranks stay fixed.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter ScalarTable ScalarTerms ScalarChain ScalarIteration
  RealDegree.Bracket ScalarIteration.History
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ atTop} {a : ℝ} {A B : Region}
  {U : AddMonoid.End (Space (gaussian I u hu))}
  [Module ℚ (Space (gaussian I u hu))] {D : Old (Space (gaussian I u hu))}
  (hd : InAmbient (ambient (gaussian I u hu)) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient (gaussian I u hu)) D)
  (keep : ∀ f, Preserves D (MatrixSlots.operation I u hu f))
  (gen : Admissible D U) (z : uniform U)
local notation "S" => gaussian I u hu

structure Realization (D : Old (Space S)) (a : ℝ) (X : AddMonoid.End (Space S)) : Prop where
  bij : Bijective X
  graph : (ambient S).alg.has (ScalarTerms.graph X)
  preserves : Preserves D X
  grid_eq : potential D X = grid
  curve_eq : curve D X = family a
  rate_eq : ScalarIteration.rate D X = a

include hd l cl keep gen z

theorem parametric (b : Bijective U) (m : a ∈ rangeA) (d : Partition A B a (5/6-a)) :
    Realization D a (action A B U) := by
  have ex := experiment hd l keep gen z d
  have pr : Preserves D (action A B U) := preserving hd keep gen A B
  have eq : curve D (action A B U) = family a := ex.real_curve hd cl l pr
  refine ⟨invertible l keep z d b,ex.evaluated,pr,?_,eq,?_⟩
  · funext n
    rw [← History.integer hd cl ex.evaluated pr l,eq]
    exact RealDegree.Bracket.integer m n
  exact (ex.real_rate hd cl l pr).trans (max_eq_left (by linarith only [m.1]))

theorem attainable (b : Bijective U) (m : a ∈ rangeA) :
    ∃ X, Realization D a X := by
  obtain ⟨A,B,d⟩ := realize (show 0 ≤ a by linarith only [m.1])
    (show 0 ≤ 5/6-a by linarith only [m.2]) (by linarith only)
  exact ⟨_,parametric hd l cl keep gen z b m d⟩

#print axioms parametric
#print axioms attainable

end Graviterra.ProbabilityMask
end

end ProbabilityMaskRange

section ProbabilityMaskExact

/-!
# Graviterra — sharp identified sets for one common integer profile

For a fixed system, the same family realizes the full rate interval
and every individual value in the sharp observation band. This is a
pointwise assertion about the band. An arbitrary function between its
boundaries need not be a realizable profile.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat ScalarTable ScalarTerms ScalarChain ScalarIteration
  ScalarIteration.History

variable {S : Hat.System} {D : Old (Space S)} {U : AddMonoid.End (Space S)}

def Eligible (D : Old (Space S)) (X : AddMonoid.End (Space S)) : Prop :=
  Bijective X ∧ (ambient S).alg.has (ScalarTerms.graph X) ∧ Preserves D X ∧
    potential D X = RealDegree.Bracket.grid

structure Fits (D : Old (Space S)) (a : ℝ) (X : AddMonoid.End (Space S)) : Prop where
  fits : Eligible D X
  exact_rate : rate D X = a
  curve_eq : curve D X = RealDegree.Bracket.family a

structure Exact (D : Old (Space S)) : Prop where
  whole : ∀ a ∈ RealDegree.Bracket.rangeA, ∃ X, Fits D a X
  rates : ∀ a, (∃ X, Eligible D X ∧ rate D X = a) ↔ a ∈ RealDegree.Bracket.rangeA
  readings : ∀ q y, (∃ X, Eligible D X ∧ curve D X q = y) ↔
    y ∈ Icc (RealDegree.Bracket.low q) (RealDegree.Bracket.high q)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (cl : ScalarGenerated.Closed (ambient S) D) (gen : Admissible D U)
include hd l cl gen

theorem exact_of_family (h : ∀ a ∈ RealDegree.Bracket.rangeA, ∃ X, Fits D a X) :
    Exact D := by
  refine ⟨h,?_,?_⟩
  · intro a
    constructor
    · rintro ⟨X,⟨_,hx,p,e⟩,rfl⟩
      exact (bracket hd cl l hx p gen e).1
    intro e
    obtain ⟨X,hX⟩ := h a e
    exact ⟨X,hX.fits,hX.exact_rate⟩
  intro q y
  constructor
  · rintro ⟨X,⟨_,hx,p,e⟩,rfl⟩
    exact (bracket hd cl l hx p gen e).2 q
  intro e
  obtain ⟨a,ha,t⟩ := RealDegree.Bracket.through e.1 e.2
  obtain ⟨X,hX⟩ := h a ha
  exact ⟨X,hX.fits,(congrFun hX.curve_eq q).trans t⟩

#print axioms exact_of_family

end Graviterra.ProbabilityMask
end

end ProbabilityMaskExact

section MatrixCutsPrefix

/-!
# Graviterra — operators supported on a fixed prefix of tensor slots

Each output reads an input with the same suffix or returns zero.
Crucially the choice of source prefix and the decision to return zero
depend only on the output prefix. An arbitrary suffix-controlled rule
would not justify the argument through changes of frame.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

def FirstAt {N m : ℕ} (h : N ≤ m) (A : AddMonoid.End (Stage N m)) : Prop :=
  ∃ g : Word N → Option (Word N), ∀ (x : Stage N m) (w : Word m),
    read N m (A x) w = match g (fun i => w (Fin.castLE h i)) with
      | none => 0
      | some w' => read N m x (fun j => if hj : j.val < N then w' ⟨j.val,hj⟩ else w j)

theorem room (n : ℕ) : depth n ≤ slots n := by
  have h := le_self_pow₀ (show (1:ℕ) ≤ n+1 from Nat.succ_pos n) (by decide : (4:ℕ) ≠ 0)
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

end Graviterra.MatrixCuts

#print axioms Graviterra.MatrixCuts.room

end
end MatrixCutsPrefix

section MatrixSlotsFirst

/-!
# Graviterra — the source mask is independent of the tail

The coarser decision on N first bits can be evaluated using the
prefix of N whole exterior symbols. All remaining slots are copied
unchanged. This is the hypothesis needed for cut transport.
-/

noncomputable section
namespace Graviterra.MatrixSlots
open Shear

theorem first {N m : ℕ} (h : N ≤ m) (f : Mask (Bits N)) :
    MatrixCuts.FirstAt h (slotMap h f) := by
  refine ⟨fun w => (f (fun i => (w i).1)).map (fun b i => (b i,(w i).2)),?_⟩
  intro x w
  rw [read_slotMap]
  simp only
  unfold headBits
  cases e : f (fun i => (w (Fin.castLE h i)).1) <;> rfl

theorem first_single (f : Family) (n : ℕ) (h : depth n ≤ slots n) :
    MatrixCuts.FirstAt h (single f n) := first h (f n)

#print axioms first
#print axioms first_single

end Graviterra.MatrixSlots

end
end MatrixSlotsFirst

section MatrixSlotsCommute

/-!
# Graviterra — commuting with the tensor shear in every reserved slot

For any slot matrix with two equal diagonal halves and zero off
those halves, every partial selection of multiplicity rows commutes
with its tensor power. This includes the shear and its cubing map.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Shear Finset
variable {N m : ℕ}

def Aligned (B : Mat N) : Prop :=
  ∀ a b (i j : Bool × Bool), B (a,i) (b,j) =
    if a = b then B (false,i) (false,j) else 0

theorem increments (N : ℕ) (c d : ℤ) : Aligned (close (increment N c d)) := by
  intro a b i j
  by_cases h : a = b
  · subst b
    simp [close,increment,low,Matrix.one_apply]
  simp [close,increment,low,h]

variable (h : N ≤ m)
instance residualFintype : Fintype (Residual h) := Fintype.ofFinite _

lemma prefix_entry (B : Mat N) (hb : Aligned B)
    (a b : Bits N) (x y : Residual h) :
    tp m B (fill a x.val) (fill b y.val) =
    if a = b then tp m B x.val y.val else 0 := by
  by_cases e : a = b
  · subst b
    rw [ite_eq_left rfl,tp_apply,tp_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.val < N
    · have hx : x.val i = (false,(x.val i).2) :=
        Prod.ext (congrFun x.property ⟨i.val,hi⟩) rfl
      have hy : y.val i = (false,(y.val i).2) :=
        Prod.ext (congrFun y.property ⟨i.val,hi⟩) rfl
      unfold fill
      rw [dite_eq_left hi,dite_eq_left hi,hb,ite_eq_left rfl]
      exact congrArg₂ B hx.symm hy.symm
    unfold fill
    rw [dite_eq_right hi,dite_eq_right hi]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  rw [ite_eq_right e,tp_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ (Fin.castLE h i))
  unfold fill
  have hi' : (Fin.castLE h i).val < N := i.isLt
  rw [dite_eq_left hi',dite_eq_left hi',hb]
  exact ite_eq_right hi

lemma prefix_run (B : Mat N) (hb : Aligned B)
    (v : Coords N m) (a : Bits N) (x : Residual h) :
    run m B v (fill a x.val) = ∑ y : Residual h, tp m B x.val y.val * v (fill a y.val) := by
  rw [run_apply,← Equiv.sum_comp (split h).symm,Fintype.sum_prod_type]
  change (∑ b : Bits N, ∑ y : Residual h,
    tp m B (fill a x.val) (fill b y.val) * v (fill b y.val)) = _
  rw [Finset.sum_eq_single a]
  · simp only [prefix_entry h B hb,ite_true]
  · intro b _ ne
    simp only [prefix_entry h B hb,ite_eq_right (Ne.symm ne),zero_mul,sum_const_zero]
  simp

lemma group_shift (c d : ℤ) (x : Stage N m) (a : Bits N) (v : Residual h) :
    group h (T N (1+2*c) (2*d) m x) a v =
      ∑ y : Residual h, tp m (close (increment N c d)) v.val y.val * group h x a y := by
  rw [group_apply,read_T,prefix_run h _ (increments N c d)]
  rfl

theorem commutes_T (f : Mask (Bits N)) (c d : ℤ) :
    slotMap h f * T N (1+2*c) (2*d) m = T N (1+2*c) (2*d) m * slotMap h f := by
  apply AddMonoidHom.ext
  intro x
  apply (group h).injective
  funext a v
  change group h (slotMap h f (T N (1+2*c) (2*d) m x)) a v =
    group h (T N (1+2*c) (2*d) m (slotMap h f x)) a v
  rw [group_shift]
  simp only [group_slotMap,Mask.apply]
  cases e : f a with
  | none => simp [Mask.lookup]
  | some b => exact group_shift h c d x b v

theorem commutes_U (f : Mask (Bits N)) : slotMap h f * U N m = U N m * slotMap h f := by
  simpa only [mul_zero,add_zero,mul_one,T_U] using commutes_T h f 0 1

theorem commutes_L (f : Mask (Bits N)) : slotMap h f * L N m = L N m * slotMap h f := by
  simpa only [show (1:ℤ)+2*1 = 3 by rfl,mul_zero,L] using commutes_T h f 1 0

#print axioms increments
#print axioms prefix_entry
#print axioms prefix_run
#print axioms commutes_T
#print axioms commutes_U
#print axioms commutes_L

end Graviterra.MatrixSlots

end
end MatrixSlotsCommute

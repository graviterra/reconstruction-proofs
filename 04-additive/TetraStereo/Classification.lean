module

public import Mathlib.Order.Closure
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Independent composition and least generators

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Adapted from the four Replication sources Basis, Ranking, Amplify and Realize.
The two statements spell out the definitions for direct comparison.
-/

/-!
# A finite anti-exchange closure has a least generator
The ambient type need not be finite. A closure of a finite set is assumed finite.
-/

namespace Replication

open Finset

variable {X : Type*} [DecidableEq X]

/-- Neither of two different points outside the closure can supply the other
when each is adjoined separately to the same reference set. -/
def AntiExchange (c : ClosureOperator (Finset X)) : Prop :=
  ∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
    x ∈ c (insert y A) → y ∈ c (insert x A) → x = y

def extreme (c : ClosureOperator (Finset X)) (D : Finset X) : Finset X :=
  D.filter fun x => x ∉ c (D.erase x)

/-- The least generator is defined by inclusion in *every* generator. -/
def LeastBases (c : ClosureOperator (Finset X)) : Prop :=
  ∀ D, c D = D → ∃ B, c B = D ∧ ∀ A, c A = D → B ⊆ A

variable {c : ClosureOperator (Finset X)}

omit [DecidableEq X] in
lemma smaller_closed {A D : Finset X} (h : A ⊆ D) (hD : c D = D) :
    c A ⊆ D := by
  have m := c.monotone (show A ≤ D from h)
  rw [hD] at m
  exact m

lemma erase_outside (ae : AntiExchange c) {A D : Finset X}
    (hA : c A = A) (hD : c D = D) (h : A ⊂ D) :
    ∃ x ∈ D, x ∉ A ∧ c (D.erase x) = D.erase x := by
  classical
  let P := D.powerset.filter (fun S => A ⊆ S ∧ S ≠ D ∧ c S = S)
  have ap : A ∈ P :=
    mem_filter.mpr ⟨mem_powerset.mpr h.1, Subset.rfl, ne_of_ssubset h, hA⟩
  obtain ⟨B, hb, m⟩ := exists_max_image P card ⟨A, ap⟩
  obtain ⟨hbD, hab, hne, hc⟩ := mem_filter.mp hb
  have bd := mem_powerset.mp hbD
  have add (y : X) (hy : y ∈ D) (hn : y ∉ B) : c (insert y B) = D := by
    by_contra hd
    have i : insert y B ⊆ D := insert_subset hy bd
    have bs : B ⊆ c (insert y B) :=
      fun z hz => c.le_closure (insert y B) (mem_insert_of_mem hz)
    have cp : c (insert y B) ∈ P :=
      mem_filter.mpr ⟨mem_powerset.mpr (smaller_closed i hD),
        Subset.trans hab bs, hd, c.idempotent _⟩
    have sm : B ⊂ c (insert y B) :=
      ⟨bs, fun back => hn (back (c.le_closure _ (mem_insert_self y B)))⟩
    exact (not_lt_of_ge (m _ cp)) (card_lt_card sm)
  obtain ⟨x, hx, hxb⟩ := exists_mem_notMem_of_card_lt_card
    (card_lt_card (show B ⊂ D from ⟨bd, fun rev => hne (Subset.antisymm bd rev)⟩))
  refine ⟨x, hx, fun ha => hxb (hab ha), ?_⟩
  have e : D.erase x = B := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨ne, hyD⟩ := mem_erase.mp hy
      by_contra hn
      apply ne
      apply ae (A := B)
      · rwa [hc]
      · rwa [hc]
      · rwa [add x hx hxb]
      · rwa [add y hyD hn]
    · intro y hy
      exact mem_erase.mpr ⟨fun he => hxb (he ▸ hy), bd hy⟩
  rwa [e]

lemma extreme_required {D A : Finset X} (ha : c A = D) :
    extreme c D ⊆ A := by
  intro x hx
  obtain ⟨hxd, hxn⟩ := mem_filter.mp hx
  by_contra hn
  have ad : A ⊆ D := ha ▸ c.le_closure A
  have sub : A ⊆ D.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => hn (e ▸ hy), ad hy⟩
  exact hxn (c.monotone (show A ≤ D.erase x from sub) (ha.symm ▸ hxd))

theorem extreme_generates (ae : AntiExchange c) {D : Finset X} (hd : c D = D) :
    c (extreme c D) = D := by
  have sub : c (extreme c D) ⊆ D := smaller_closed (filter_subset _ _) hd
  apply Subset.antisymm sub
  by_contra nh
  obtain ⟨x, hx, n, closed⟩ := erase_outside ae (c.idempotent _) hd ⟨sub, nh⟩
  apply n
  apply c.le_closure
  apply mem_filter.mpr
  refine ⟨hx, ?_⟩
  rw [closed]
  exact notMem_erase _ _

lemma insert_equal_of_mem {A : Finset X} {x y : X} (h : x ∈ c (insert y A)) :
    c (insert x A) ⊆ c (insert y A) := by
  apply smaller_closed _ (c.idempotent _)
  exact insert_subset h (fun _ ha => c.le_closure _ (mem_insert_of_mem ha))

end Replication

namespace Replication
open Finset

theorem antiExchange_iff_leastBases {X : Type*} [DecidableEq X]
    {c : ClosureOperator (Finset X)} :
    (∀ ⦃A : Finset X⦄ ⦃x y : X⦄, x ∉ c A → y ∉ c A →
      x ∈ c (insert y A) → y ∈ c (insert x A) → x = y) ↔
    ∀ D, c D = D → ∃ B, c B = D ∧ ∀ A, c A = D → B ⊆ A := by
  change AntiExchange c ↔ LeastBases c
  constructor
  · intro ae D hd
    exact ⟨_, extreme_generates ae hd, fun _ h => extreme_required h⟩
  · intro h A x y hx _ hxy hyx
    by_contra n
    have he : c (insert y A) = c (insert x A) :=
      Subset.antisymm (insert_equal_of_mem hyx) (insert_equal_of_mem hxy)
    obtain ⟨B, hb, least⟩ := h _ (c.idempotent (insert x A))
    have ba : B ⊆ A := by
      intro z hz
      rcases mem_insert.mp (least _ rfl hz) with zx | za
      · rcases mem_insert.mp (least _ he hz) with zy | za
        · exact (n (zx.symm.trans zy)).elim
        · exact za
      · exact za
    apply hx
    have m := c.monotone (show B ≤ A from ba)
    rw [hb] at m
    exact m (c.le_closure _ (mem_insert_self x A))

end Replication

/-!
# Compatible rankings through closed sets

Remove one extreme point at a time, keeping the prescribed closed set B
until all points outside B have been removed.
-/
namespace Replication
open Finset

variable {X : Type*} [DecidableEq X] {c : ClosureOperator (Finset X)}

lemma peel (ae : AntiExchange c) (h0 : c ∅ = ∅)
    {B S : Finset X} (hB : c B = B) (hs : c S = S) (hn : S.Nonempty) :
    ∃ p ∈ S, (p ∈ B → S ⊆ B) ∧ c (S.erase p) = S.erase p := by
  by_cases sb : S ⊆ B
  · obtain ⟨p, hp, _, h⟩ := erase_outside ae h0 hs
      ⟨empty_subset _, fun e => by
        obtain ⟨x, hx⟩ := hn
        exact notMem_empty _ (e hx)⟩
    exact ⟨p, hp, fun _ => sb, h⟩
  · have hi : c (S ∩ B) = S ∩ B :=
      Subset.antisymm
        (fun _ hz => mem_inter.mpr
          ⟨smaller_closed inter_subset_left hs hz, smaller_closed inter_subset_right hB hz⟩)
        (c.le_closure _)
    obtain ⟨p, hp, np, h⟩ := erase_outside ae hi hs
      ⟨inter_subset_left, fun e => sb (fun _ hx => (mem_inter.mp (e hx)).2)⟩
    exact ⟨p, hp, fun pb => False.elim (np (mem_inter.mpr ⟨hp, pb⟩)), h⟩

lemma rank_on (ae : AntiExchange c) (h0 : c ∅ = ∅)
    {B : Finset X} (hB : c B = B) (S : Finset X) (hs : c S = S) :
    ∃ r : X → ℕ, (∀ x ∈ S, r x < S.card) ∧
      (∀ x ∈ S, x ∈ B → ∀ y ∈ S, y ∉ B → r x < r y) ∧
      (∀ A ⊆ S, ∀ z ∈ c A, z ∉ A → ∃ y ∈ A, r z < r y) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hn
    · subst S
      refine ⟨fun _ => 0, by simp, by simp, ?_⟩
      intro A h z hz
      exact False.elim (notMem_empty _ (smaller_closed h h0 hz))
    obtain ⟨p, hp, last, ht⟩ := peel ae h0 hB hs hn
    obtain ⟨r, bound, cut, dep⟩ := ih (S.erase p) (erase_ssubset hp) ht
    let r' := fun x => if x = p then (S.erase p).card else r x
    have top : r' p = (S.erase p).card := ite_eq_left rfl
    have old (x) (hx : x ∈ S.erase p) : r' x = r x :=
      ite_eq_right (mem_erase.mp hx).1
    have ahead (x) (hx : x ∈ S.erase p) : r' x < r' p := by
      rw [old x hx, top]
      exact bound x hx
    refine ⟨r', ?_, ?_, ?_⟩
    · intro x hx
      have lt : r' p < S.card := by rw [top]; exact card_lt_card (erase_ssubset hp)
      by_cases e : x = p
      · rwa [e]
      exact (ahead _ (mem_erase.mpr ⟨e, hx⟩)).trans lt
    · intro x hx xb y hy yb
      have xt : x ∈ S.erase p := mem_erase.mpr
        ⟨fun e => yb (last (e ▸ xb) hy), hx⟩
      by_cases e : y = p
      · rw [e]
        exact ahead _ xt
      have yt := mem_erase.mpr ⟨e, hy⟩
      rw [old _ xt, old _ yt]
      exact cut _ xt xb _ yt yb
    · intro A ha z hz zn
      by_cases pa : p ∈ A
      · have zt : z ∈ S.erase p := mem_erase.mpr
          ⟨fun e => zn (e.symm ▸ pa), smaller_closed ha hs hz⟩
        exact ⟨p, pa, ahead _ zt⟩
      have at' : A ⊆ S.erase p := by
        intro x hx
        exact mem_erase.mpr ⟨fun e => pa (e ▸ hx), ha hx⟩
      obtain ⟨y, hy, lt⟩ := dep A at' z hz zn
      exact ⟨y, hy, by rw [old _ (smaller_closed at' ht hz), old _ (at' hy)]; exact lt⟩

variable [Fintype X]

theorem compatible_rank (ae : AntiExchange c) (h0 : c ∅ = ∅) (B : Finset X) :
    ∃ r : X → ℕ, (∀ x, r x < Fintype.card X) ∧
      (∀ x ∈ c B, ∀ y ∉ c B, r x < r y) ∧
      (∀ A : Finset X, ∀ z ∈ c A, z ∉ A → ∃ y ∈ A, r z < r y) := by
  have h : c univ = univ := Subset.antisymm (subset_univ _) (c.le_closure _)
  obtain ⟨r, bound, cut, dep⟩ := rank_on ae h0 (c.idempotent B) univ h
  exact ⟨r, fun x => bound x (mem_univ _),
    fun x hx y hy => cut x (mem_univ _) hx y (mem_univ _) hy,
    fun A => dep A (subset_univ _)⟩

end Replication

/-!
# Anti-exchange from independent tests

Use nonnegative multiplicative scores. Exponentiation identifies these
with additive log-scores allowing impossible outcomes (score zero here).
An experiment observes the maximum over its alternatives. On an empty
family the predicate below returns false, recording nonemptiness.
-/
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

variable {s : W → X → ℝ}

lemma repeat_probe (exp : Experiment s) (t u : W) (n : ℕ) :
    ∃ w, ∀ x, s w x = s t x ^ n * s u x := by
  induction n with
  | zero => exact ⟨u, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨v, hv⟩ := exp.product t w
    exact ⟨v, fun x => by rw [hv, hw, pow_succ', mul_assoc]⟩

lemma amplify {a b r d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hr : 0 ≤ r) (hd : 0 < d) :
    ∃ n : ℕ, a ^ n * r < b ^ n * d := by
  have hb := ha.trans_lt hab
  rcases hr.eq_or_lt with hr | hr
  · exact ⟨0, by simp [← hr, hd]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hd hr) ((div_lt_one hb).mpr hab)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hb n) hr, mul_comm d] at hn
  exact ⟨n, hn⟩

variable [DecidableEq X]

lemma new_member {A : Finset X} {x y : X}
    (hh : Hidden s (insert y A) x) (t : W) (win : ∀ a ∈ A, s t a < s t x) :
    s t x ≤ s t y := by
  obtain ⟨z, hz, hle⟩ := hh t
  rcases mem_insert.mp hz with rfl | hz
  · exact hle
  · exact False.elim ((win _ hz).not_ge hle)

/-- Repeating one strict victory forces equality on any appended probe. -/
theorem probe_comparison (exp : Experiment s) {A : Finset X} {x y : X}
    (nx : ¬Hidden s A x) (xy : Hidden s (insert y A) x)
    (yx : Hidden s (insert x A) y) (u : W) : s u x ≤ s u y := by
  rcases A.eq_empty_or_nonempty with h | h
  · exact new_member xy u (by simp [h])
  obtain ⟨t, nt⟩ := not_forall.mp nx
  have win (a) (ha : a ∈ A) : s t a < s t x :=
    lt_of_not_ge fun hle => nt ⟨a, ha, hle⟩
  have lower := new_member xy t win
  have tie := le_antisymm lower
    (new_member yx t (fun a ha => (win a ha).trans_le lower))
  by_contra hn
  have hp : 0 < s u x := (exp.nonneg u y).trans_lt (lt_of_not_ge hn)
  obtain ⟨a, ha, maxa⟩ := A.exists_max_image (s t) h
  obtain ⟨b, _, maxb⟩ := A.exists_max_image (s u) h
  obtain ⟨n, hn'⟩ := amplify (exp.nonneg t a) (win a ha) (exp.nonneg u b) hp
  obtain ⟨w, hw⟩ := repeat_probe exp t u n
  have victory (z) (hz : z ∈ A) : s w z < s w x := by
    rw [hw, hw]
    exact lt_of_le_of_lt
      (mul_le_mul (pow_le_pow_left₀ (exp.nonneg t z) (maxa z hz) n) (maxb z hz)
        (exp.nonneg u z) (pow_nonneg (exp.nonneg t a) _)) hn'
  have positive : 0 < s t x := (exp.nonneg t a).trans_lt (win a ha)
  have hle := new_member xy w victory
  rw [hw, hw, ← tie] at hle
  exact hn (le_of_mul_le_mul_left hle (pow_pos positive n))

theorem composition_antiExchange (exp : Experiment s)
    {c : ClosureOperator (Finset X)} (rep : Realizes s c) : AntiExchange c := by
  intro A x y nx ny xy yx
  rw [rep] at nx ny xy yx
  exact exp.distinguishes x y fun u =>
    le_antisymm (probe_comparison exp nx xy yx u) (probe_comparison exp ny yx xy u)

theorem composition_leastBases (exp : Experiment s)
    {c : ClosureOperator (Finset X)} (rep : Realizes s c) : LeastBases c :=
  antiExchange_iff_leastBases.mp (composition_antiExchange exp rep)

end Replication

/-!
# Every finite convex geometry arises from independent composition

The primitive scores are natural numbers in additive units. Exponentiation
gives positive multiplicative scores. The construction realizes the same
closure at one slot and over all words, including the empty word.
-/
namespace Replication
open Finset

variable {X I : Type*}

def weight (f : I → X → ℕ) (w : List I) (x : X) : ℕ :=
  (w.map (fun i => f i x)).sum

def score (f : I → X → ℕ) (w : List I) (x : X) : ℝ := 2 ^ weight f w x

lemma score_append (f : I → X → ℕ) (w v : List I) (x : X) :
    score f (w ++ v) x = score f w x * score f v x := by
  have join : weight f (w ++ v) x = weight f w x + weight f v x := by
    simp [weight]
  unfold score
  rw [join, pow_add]

lemma word_bound {f : I → X → ℕ} {A : Finset X} {z : X}
    (bound : ∀ i, A.card * f i z ≤ ∑ y ∈ A, f i y) (w : List I) :
    A.card * weight f w z ≤ ∑ y ∈ A, weight f w y := by
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    simp only [weight, List.map_cons, List.sum_cons, Nat.mul_add, sum_add_distrib]
    exact Nat.add_le_add (bound i) ih

lemma average_hides {f : I → X → ℕ} {A : Finset X} {z : X} (hn : A.Nonempty)
    (bound : ∀ i, A.card * f i z ≤ ∑ y ∈ A, f i y) : Hidden (score f) A z := by
  intro w
  by_contra lose
  have small (y) (hy : y ∈ A) : weight f w y < weight f w z := by
    apply lt_of_not_ge
    exact fun h => lose ⟨y, hy, pow_le_pow_right₀ one_le_two h⟩
  have total : ∑ y ∈ A, weight f w y < ∑ _y ∈ A, weight f w z :=
    sum_lt_sum_of_nonempty hn small
  rw [sum_const_nat (f := fun _ : X => weight f w z) (m := weight f w z) (fun _ _ => rfl)] at total
  exact (not_lt_of_ge (word_bound bound w)) total

variable [DecidableEq X] [Fintype X] {c : ClosureOperator (Finset X)}

/-- Both primitive observations and the full set of composite observations
recover exactly the specified closure. -/
theorem integral_realization (ae : AntiExchange c) (h0 : c ∅ = ∅) :
    ∃ f : Finset X → X → ℕ, Realizes (score f) c ∧
      Realizes (fun i => score f [i]) c ∧
      ∀ i x, f i x ≤ (Fintype.card X + 1) ^ Fintype.card X := by
  let r := fun B => Classical.choose (compatible_rank ae h0 B)
  have ranks (B : Finset X) := Classical.choose_spec (compatible_rank ae h0 B)
  let M := Fintype.card X + 1
  have hm : 1 ≤ M := Nat.succ_pos _
  let f := fun (i : Finset X) (x : X) => M ^ r i x
  have inside (A : Finset X) (z) (hz : z ∈ c A) : Hidden (score f) A z := by
    by_cases hin : z ∈ A
    · exact fun _ => ⟨z, hin, le_rfl⟩
    have hn : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with e | n
      · rw [e, h0] at hz
        exact False.elim (notMem_empty _ hz)
      exact n
    apply average_hides hn
    intro i
    obtain ⟨y, hy, hi⟩ := (ranks i).2.2 A z hz hin
    calc
      A.card * f i z ≤ M * f i z := Nat.mul_le_mul_right _ ((card_le_univ A).trans (Nat.le_succ _))
      _ = M ^ (r i z + 1) := (pow_succ' M (r i z)).symm
      _ ≤ f i y := pow_le_pow_right₀ hm hi
      _ ≤ ∑ a ∈ A, f i a := single_le_sum (f := f i) (fun _ _ => Nat.zero_le _) hy
  have outside (A : Finset X) (z) (hh : Hidden (fun i => score f [i]) A z) : z ∈ c A := by
    by_contra hz
    obtain ⟨a, ha, hle⟩ := hh A
    have hlt : 1 < M := Nat.succ_lt_succ (Fintype.card_pos_iff.mpr ⟨z⟩)
    have lt : f A a < f A z := (pow_lt_pow_iff_right₀ hlt).mpr
      ((ranks A).2.1 a (c.le_closure A ha) z hz)
    simp [score, weight] at hle
    exact (not_lt_of_ge hle) ((pow_lt_pow_iff_right₀ one_lt_two).mpr lt)
  refine ⟨f, fun A z => ⟨inside A z, fun hh => outside A z (fun i => hh [i])⟩,
    fun A z => ⟨fun hz i => inside A z hz [i], outside A z⟩, ?_⟩
  exact fun i x => pow_le_pow_right₀ hm ((ranks i).1 x).le

omit [Fintype X] in
lemma separated {s : I → X → ℝ} (ae : AntiExchange c) (h0 : c ∅ = ∅)
    (rep : Realizes s c) {x y} (h : ∀ i, s i x = s i y) : x = y := by
  apply ae (A := ∅)
  · simp [h0]
  · simp [h0]
  · exact (rep _ _).mpr (fun i => ⟨y, mem_insert_self _ _, (h i).le⟩)
  · exact (rep _ _).mpr (fun i => ⟨x, mem_insert_self _ _, (h i).ge⟩)

end Replication

namespace Replication
open Finset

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
  change (∃ f : Finset X → X → ℕ,
    (Nonempty (List (Finset X)) ∧
      (∀ w x, 0 ≤ score f w x) ∧
      (∀ u v, ∃ w, ∀ x, score f w x = score f u x * score f v x) ∧
      (∀ x y, (∀ w, score f w x = score f w y) → x = y)) ∧
    Realizes (score f) c ∧ Realizes (fun i => score f [i]) c) ↔ AntiExchange c
  constructor
  · rintro ⟨f, ⟨avail, pos, prod, sep⟩, rep, _⟩
    exact composition_antiExchange (s := score f) ⟨avail, pos, prod, sep⟩ rep
  · intro ae
    obtain ⟨f, rep, one, _⟩ := integral_realization ae h0
    refine ⟨f, ⟨⟨[]⟩, ?_, ?_, ?_⟩, rep, one⟩
    · exact fun w x => pow_nonneg zero_le_two _
    · exact fun w v => ⟨w ++ v, score_append f w v⟩
    · exact fun _ _ h => separated ae h0 rep h

end Replication

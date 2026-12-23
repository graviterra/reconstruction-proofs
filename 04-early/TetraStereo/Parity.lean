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

@[expose] public section

-- Preserve the set-valued simplex API of the original source.
set_option linter.deprecated false
set_option linter.style.haveILetI false

/-! Graviterra · Reconstruction under independent composition · Michael J Reale, Ph.D. and ChatGPT Astra (AI) -/

/- From Contact.lean -/
section
/-!
# Tight witnesses for a minimal failure of simultaneous strict comparisons

The ground set I indexes the rivals and W indexes all allowed words.
Strict positivity is a win by the root. A minimal premise means that
no word beats all rivals but deleting any one permits a strict win.
-/
namespace Replication.FiniteBudget
open Finset

variable {I W : Type*} {g : I → W → ℝ}

structure Minimal (g : I → W → ℝ) : Prop where
  blocked : ∀ w, ¬ ∀ i, 0 < g i w
  dropOne : ∀ i, ∃ w, ∀ j, j ≠ i → 0 < g j w

def Contact (g : I → W → ℝ) (b : I → ℝ) (i : I) (w : W) : Prop :=
  g i w = b i ∧ ∀ j, j ≠ i → b j < g j w

variable [Fintype W]

/-- Lower each threshold once, keeping infeasibility and all previous
contacts. An omitted inequality always has a witness to optimize over. -/
theorem relax (h : Minimal g) (A : Finset I) :
    ∃ b : I → ℝ, (∀ i, b i ≤ 0) ∧ (∀ w, ¬ ∀ i, b i < g i w) ∧
      ∀ i ∈ A, ∃ w, Contact g b i w := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, fun _ => le_rfl, h.blocked, fun i hi => by simp at hi⟩
  | @insert i A hi ih =>
      obtain ⟨b, nb, no, old⟩ := ih
      let U := (univ : Finset W).filter fun w => ∀ j, j ≠ i → b j < g j w
      obtain ⟨v, hv⟩ := h.dropOne i
      have ne : U.Nonempty :=
        ⟨v, mem_filter.mpr ⟨mem_univ v, fun j hj => (nb j).trans_lt (hv j hj)⟩⟩
      obtain ⟨w, hw, opt⟩ := exists_max_image U (g i) ne
      have others : ∀ j, j ≠ i → b j < g j w := (mem_filter.mp hw).2
      have le : g i w ≤ b i := by
        apply le_of_not_gt
        intro gt
        apply no w
        intro j
        by_cases hj : j = i
        · subst j
          exact gt
        · exact others j hj
      let c : I → ℝ := fun j => if j = i then g i w else b j
      have same (j : I) (hj : j ≠ i) : c j = b j := ite_eq_right hj
      have ci : c i = g i w := ite_eq_left rfl
      have cb (j : I) : c j ≤ b j := by
        by_cases hj : j = i
        · subst j
          exact ci.le.trans le
        · exact (same j hj).le
      refine ⟨c, fun j => (cb j).trans (nb j), ?_, ?_⟩
      · intro u hu
        have mem : u ∈ U := mem_filter.mpr ⟨mem_univ _, fun j hj =>
          (same j hj) ▸ hu j⟩
        exact (opt u mem).not_gt (ci ▸ hu i)
      · intro j hj
        rcases mem_insert.mp hj with eq | mem
        · subst j
          exact ⟨w, ci.symm, fun k hk => (same k hk).trans_lt (others k hk)⟩
        · obtain ⟨u, eq, props⟩ := old j mem
          have neji : j ≠ i := by
            intro ji
            exact hi (ji ▸ mem)
          exact ⟨u, eq.trans (same j neji).symm,
            fun k hk => (cb k).trans_lt (props k hk)⟩

theorem contacts [Fintype I] (h : Minimal g) :
    ∃ b : I → ℝ, (∀ i, b i ≤ 0) ∧ (∀ w, ¬ ∀ i, b i < g i w) ∧
      ∀ i, ∃ w, Contact g b i w := by
  obtain ⟨b, hb, no, all⟩ := relax h univ
  exact ⟨b, hb, no, fun i => all i (mem_univ i)⟩

#print axioms contacts

end Replication.FiniteBudget
end

/- From Parity.lean -/
/-!
# A finite-budget Helly bound for additive probes

Every leaf in a minimal premise can be assigned a nonempty subset
of the probes, of cardinality at most the budget. No two receive
the same subset. We use contact words of minimum cost so that at
least one of their multiplicities must be odd.
-/
noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ}

def cost (c : J → ℕ) := ∑ j, c j

def Word (J : Type*) [Fintype J] (N : ℕ) :=
  { c : J → ℕ // 0 < cost c ∧ cost c ≤ N }

instance wordFintype : Fintype (Word J N) := by
  classical
  let f : Word J N → (J → Fin (N+1)) := fun w j =>
    ⟨w.val j, Nat.lt_succ_of_le ((single_le_sum (f := w.val)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans w.property.2)⟩
  refine Fintype.ofInjective f ?_
  intro w u he
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun he j)

def total (v : J → ℝ) (c : J → ℕ) : ℝ := ∑ j, (c j : ℝ) * v j

def avg (v : I → J → ℝ) (i : I) (w : Word J N) :=
  total (v i) w.val / (cost w.val : ℝ)

def oddSet (c : J → ℕ) : Finset J := univ.filter fun j => c j % 2 = 1

lemma oddSet_card (c : J → ℕ) : (oddSet c).card ≤ cost c := by
  have le : ∑ _j ∈ oddSet c, (1 : ℕ) ≤ ∑ j ∈ oddSet c, c j := by
    refine sum_le_sum fun j hj => ?_
    have := (mem_filter.mp hj).2
    omega
  rw [sum_const, smul_eq_mul, mul_one] at le
  exact le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

lemma double_cost {c a b : J → ℕ} (eq : ∀ j, c j + c j = a j + b j) :
    cost c + cost c = cost a + cost b := by
  unfold cost
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => eq j

lemma double_total (v : J → ℝ) {c a b : J → ℕ} (eq : ∀ j, c j + c j = a j + b j) :
    total v c + total v c = total v a + total v b := by
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, eq]

lemma pos_cost (w : Word J N) : (0 : ℝ) < cost w.val := Nat.cast_pos.mpr w.property.1

lemma midpoint_exists {u w : Word J N} (eq : oddSet u.val = oddSet w.val) :
    ∃ z : Word J N, ∀ j, z.val j + z.val j = u.val j + w.val j := by
  let c : J → ℕ := fun j => (u.val j + w.val j) / 2
  have twice (j : J) : c j + c j = u.val j + w.val j := by
    have h : j ∈ oddSet u.val ↔ j ∈ oddSet w.val := by rw [eq]
    simp only [oddSet, mem_filter, mem_univ, true_and] at h
    dsimp [c]
    omega
  have hc := double_cost twice
  have hu := u.property
  have hw := w.property
  exact ⟨⟨c, by omega⟩, twice⟩

lemma midpoint_win {u w z : Word J N} {v : I → J → ℝ} {i : I} {b : ℝ}
    (eq : ∀ j, z.val j + z.val j = u.val j + w.val j)
    (left : b ≤ avg v i u) (right : b < avg v i w) :
    b < avg v i z := by
  have a := (le_div_iff₀ (pos_cost u)).mp left
  have d := (lt_div_iff₀ (pos_cost w)).mp right
  have h := add_lt_add_of_le_of_lt a d
  rw [← mul_add, ← Nat.cast_add, ← double_cost eq, Nat.cast_add, mul_add,
    ← double_total (v i) eq] at h
  apply (lt_div_iff₀ (pos_cost z)).mpr
  exact lt_of_not_ge fun hn => h.not_ge (add_le_add hn hn)

lemma halve {w : Word J N} (he : oddSet w.val = ∅) :
    ∃ z : Word J N, cost z.val < cost w.val ∧
      ∀ v : I → J → ℝ, ∀ i, avg v i z = avg v i w := by
  let c : J → ℕ := fun j => w.val j / 2
  have twice (j : J) : c j + c j = w.val j + (0 : ℕ) := by
    have h : j ∉ oddSet w.val := by simp [he]
    simp only [oddSet, mem_filter, mem_univ, true_and] at h
    dsimp [c]
    omega
  have hc := double_cost (b := fun _ => 0) twice
  have hz : cost (fun _ : J => 0) = 0 := by simp [cost]
  rw [hz, Nat.add_zero] at hc
  have h := w.property
  let z : Word J N := ⟨c, by omega⟩
  refine ⟨z, show cost c < cost w.val by omega, ?_⟩
  intro v i
  have ht := double_total (v i) (b := fun _ => 0) twice
  have zero : total (v i) (fun _ => 0) = 0 := by simp [total]
  rw [zero, add_zero] at ht
  apply (div_eq_div_iff (pos_cost z).ne' (pos_cost w).ne').mpr
  change total (v i) c * (cost w.val : ℝ) = total (v i) w.val * (cost c : ℝ)
  rw [← hc, ← ht, Nat.cast_add, mul_add, add_mul]

variable {v : I → J → ℝ} {b : I → ℝ}

lemma odd_contact {i : I} (h : ∃ w : Word J N, Contact (avg v) b i w) :
    ∃ w : Word J N, Contact (avg v) b i w ∧ oddSet w.val ≠ ∅ := by
  classical
  let S := (univ : Finset (Word J N)).filter fun w => Contact (avg v) b i w
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw, best⟩ := exists_min_image S (fun z => cost z.val)
    ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
  obtain ⟨eq, gt⟩ := (mem_filter.mp hw).2
  refine ⟨w, ⟨eq, gt⟩, ?_⟩
  intro even
  obtain ⟨z, lt, same⟩ := halve (I := I) even
  have ok : Contact (avg v) b i z :=
    ⟨(same v i).trans eq, fun j hj => (gt j hj).trans_eq (same v j).symm⟩
  exact lt.not_ge (best z (mem_filter.mpr ⟨mem_univ _, ok⟩))

lemma contact_le {i j : I} {w : Word J N} (h : Contact (avg v) b i w) : b j ≤ avg v j w := by
  by_cases hj : j = i
  · subst j
    exact h.1.symm.le
  · exact (h.2 j hj).le

/-- Each indispensable rival receives a different nonempty set of odd counts,
of size at most the budget. -/
theorem parity_injection [Fintype I] (h : Minimal (avg (N := N) v)) :
    ∃ f : I → Finset J, Function.Injective f ∧ ∀ i, f i ≠ ∅ ∧ (f i).card ≤ N := by
  classical
  obtain ⟨b, _, no, havew⟩ := contacts h
  choose w hw ne using fun i => odd_contact (havew i)
  refine ⟨fun i => oddSet (w i).val, ?_, fun i =>
    ⟨ne i, (oddSet_card _).trans (w i).property.2⟩⟩
  intro i j eq
  by_contra ij
  obtain ⟨z, hz⟩ := midpoint_exists (u := w i) (w := w j) eq
  apply no z
  intro k
  by_cases kj : k = j
  · subst k
    exact midpoint_win (u := w j) (w := w i)
      (fun t => (hz t).trans (Nat.add_comm _ _)) (contact_le (hw j)) ((hw i).2 j (Ne.symm ij))
  · exact midpoint_win hz (contact_le (hw i)) ((hw j).2 k kj)

theorem finite_helly [Fintype I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I ≤ 2 ^ Fintype.card J - 1 := by
  classical
  obtain ⟨f, inj, size⟩ := parity_injection h
  let U := (univ : Finset J).powerset
  have emp : (∅ : Finset J) ∈ U := mem_powerset.mpr (empty_subset _)
  have sub : univ.image f ⊆ U.erase ∅ := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact mem_erase.mpr ⟨(size i).1, mem_powerset.mpr (subset_univ _)⟩
  have c := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ, card_erase_of_mem emp,
    show U.card = 2 ^ Fintype.card J by simp [U]] at c
  exact c

/-- Budget-sensitive count, with j+1 running from one to min(N,d). -/
theorem budget_helly [Fintype I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I ≤ ∑ j ∈ range (min N (Fintype.card J)), Nat.choose (Fintype.card J) (j+1) := by
  classical
  obtain ⟨f, inj, size⟩ := parity_injection h
  let U (j : ℕ) := (univ : Finset J).powersetCard (j+1)
  let A := range (min N (Fintype.card J))
  have sub : univ.image f ⊆ A.biUnion U := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr (size i).1)
    have le := (size i).2
    have lim := card_le_univ (f i)
    refine mem_biUnion.mpr ⟨(f i).card - 1, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_univ _, by omega⟩⟩
  have c := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injective _ inj, card_univ] at c
  simpa only [U, A, card_powersetCard, card_univ] using c

/-- Direct form in terms of additive totals. The hypotheses say that
all the rivals together hide the root and each deletion exposes it. -/
theorem premise_bound [Fintype I] (root : J → ℝ) (s : I → J → ℝ) (n : ℕ)
    (blocked : ∀ w : Word J n, ∃ i, total root w.val ≤ total (s i) w.val)
    (deletion : ∀ i, ∃ w : Word J n, ∀ j, j ≠ i → total (s j) w.val < total root w.val) :
    Fintype.card I ≤ ∑ k ∈ range (min n (Fintype.card J)), Nat.choose (Fintype.card J) (k+1) ∧
    Fintype.card I ≤ 2 ^ Fintype.card J - 1 := by
  let g : I → J → ℝ := fun i j => root j - s i j
  have sign (i : I) (w : Word J n) :
      0 < avg g i w ↔ total (s i) w.val < total root w.val := by
    rw [avg, lt_div_iff₀ (pos_cost w), zero_mul]
    unfold total
    simp only [g, mul_sub, sum_sub_distrib, sub_pos]
  have h : Minimal (avg (N := n) g) := by
    constructor
    · intro w win
      obtain ⟨i, weak⟩ := blocked w
      exact weak.not_gt ((sign i w).mp (win i))
    · intro i
      obtain ⟨w, win⟩ := deletion i
      exact ⟨w, fun j ne => (sign j w).mpr (win j ne)⟩
  exact ⟨budget_helly h, finite_helly h⟩

#print axioms budget_helly
#print axioms premise_bound
#print axioms parity_injection
#print axioms finite_helly

end Replication.FiniteBudget
end

/- From Wins.lean -/
/-!
# Parities used by first wins are unavailable to the blockers

Here a win means that the given root has a strictly positive average
gain over every rival simultaneously. The larger word set includes
shorter words. Blockage rules them out through the old budget N.
-/

noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ} {v : I → J → ℝ}

def wins (v : I → J → ℝ) (n : ℕ) : Finset (Word J n) := by
  classical
  exact univ.filter fun w => ∀ i, 0 < avg v i w

@[simp]
theorem mem_wins {w : Word J N} : w ∈ wins v N ↔ ∀ i, 0 < avg v i w := by
  classical
  simp [wins]

def parities (s : Finset (Word J N)) : Finset (Finset J) := by
  classical
  exact s.image fun w => oddSet w.val

lemma mem_parities {s : Finset (Word J N)} {a : Finset J} :
    a ∈ parities s ↔ ∃ w ∈ s, oddSet w.val = a := by
  classical
  unfold parities
  exact mem_image

lemma contact_inj {b : I → ℝ} {w : I → Word J N}
    (no : ∀ u : Word J N, ¬∀ i, b i < avg v i u)
    (tight : ∀ i, Contact (avg v) b i (w i)) :
    Function.Injective (fun i => oddSet (w i).val) := by
  intro i j eq
  by_contra ij
  obtain ⟨z, hz⟩ := midpoint_exists (u := w i) (w := w j) eq
  apply no z
  intro k
  by_cases kj : k = j
  · subst k
    exact midpoint_win (u := w j) (w := w i)
      (fun t => (hz t).trans (Nat.add_comm _ _)) (contact_le (tight j))
      ((tight i).2 j (Ne.symm ij))
  · exact midpoint_win hz (contact_le (tight i)) ((tight j).2 k kj)

lemma odd_first {w : Word J (N+1)} (h : Minimal (avg (N := N) v))
    (win : w ∈ wins v (N+1)) : oddSet w.val ≠ ∅ := by
  intro even
  obtain ⟨z, lt, same⟩ := halve (I := I) even
  have hw := w.property
  let u : Word J N := ⟨z.val, z.property.1, by omega⟩
  apply h.blocked u
  intro i
  exact ((mem_wins.mp win) i).trans_eq (same v i).symm

lemma avoid_first {b : I → ℝ} {u : Word J N} {i : I}
    (neg : ∀ j, b j ≤ 0) (no : ∀ a : Word J N, ¬∀ j, b j < avg v j a)
    (hu : Contact (avg v) b i u) :
    oddSet u.val ∉ parities (wins v (N+1)) := by
  intro mem
  obtain ⟨w, hw, eq⟩ := mem_parities.mp mem
  let a : Word J (N+1) := ⟨u.val, u.property.1, u.property.2.trans (Nat.le_succ _)⟩
  obtain ⟨z, hz⟩ := midpoint_exists (u := a) (w := w) eq.symm
  have twice := double_cost hz
  have ha : cost a.val ≤ N := u.property.2
  have le := w.property.2
  let c : Word J N := ⟨z.val, z.property.1, by omega⟩
  apply no c
  intro j
  exact midpoint_win (u := a) (z := z) (w := w) (i := j) (v := v)
    hz (contact_le hu) ((neg j).trans_lt ((mem_wins.mp hw) j))

lemma count_disjoint [Fintype I] {f : I → Finset J} {s : Finset (Finset J)}
    (inj : Function.Injective f) (ne : ∀ i, f i ≠ ∅) (emp : ∅ ∉ s)
    (disj : ∀ i, f i ∉ s) : Fintype.card I + s.card ≤ 2 ^ Fintype.card J - 1 := by
  classical
  let U := (univ : Finset J).powerset
  have e : (∅ : Finset J) ∈ U := mem_powerset.mpr (empty_subset _)
  have dj : Disjoint (univ.image f) s := by
    refine disjoint_left.mpr ?_
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact disj i
  have sub : univ.image f ∪ s ⊆ U.erase ∅ := by
    intro a ha
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr (subset_univ _)⟩
    rintro rfl
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨i, _, he⟩ := mem_image.mp ha
      exact ne i he
    · exact emp ha
  have c := card_le_card sub
  rw [card_union_of_disjoint dj, card_image_of_injective _ inj, card_univ,
    card_erase_of_mem e, show U.card = 2 ^ Fintype.card J by simp [U]] at c
  exact c

/-- The distinct parities of all first wins use slots unavailable to
the indispensable rivals. -/
theorem first_parity [Fintype I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I + (parities (wins v (N+1))).card ≤ 2 ^ Fintype.card J - 1 := by
  classical
  obtain ⟨b, neg, no, havew⟩ := contacts h
  choose w hw ne using fun i => odd_contact (havew i)
  apply count_disjoint (contact_inj no hw) ne
  · intro he
    obtain ⟨c, hc, even⟩ := mem_parities.mp he
    exact odd_first h hc even
  · exact fun i => avoid_first neg no (hw i)

#print axioms first_parity

end Replication.FiniteBudget
end

/- From WinRank.lean -/
/-!
# A bound on the real rank of the first winning count vectors

Choose one winning word of minimum squared norm for each parity.
The chosen words span all wins. A least-energy counterexample and
its chosen representative have a winning midpoint of smaller energy.
-/

noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ} {v : I → J → ℝ}

def energy (c : J → ℕ) : ℤ := ∑ j, (c j : ℤ)^2

def vec (w : Word J N) : J → ℝ := fun j => (w.val j : ℝ)

lemma midpoint_energy {a b c : J → ℕ} (ab : a ≠ b)
    (eq : ∀ j, c j + c j = a j + b j) (le : energy a ≤ energy b) :
    energy c < energy b := by
  have key (j : J) : 4 * (c j : ℤ)^2 + ((a j : ℤ) - b j)^2 =
      2 * ((a j : ℤ)^2 + (b j : ℤ)^2) := by
    have cast : (c j : ℤ) + c j = a j + (b j : ℤ) := by
      rw [← Nat.cast_add, ← Nat.cast_add, eq]
    nlinarith [congrArg (fun x : ℤ => x^2) cast]
  have h := sum_congr (s₁ := (univ : Finset J)) rfl (fun j _ => key j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at h
  have pos : 0 < ∑ j, ((a j : ℤ) - b j)^2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ab
    apply sum_pos' (fun _ _ => sq_nonneg _)
    refine ⟨i, mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)⟩
    exact_mod_cast hi
  unfold energy at le ⊢
  omega

lemma midpoint_span {a b c : Word J N} {L : Submodule ℝ (J → ℝ)}
    (eq : ∀ j, c.val j + c.val j = a.val j + b.val j)
    (ha : vec a ∈ L) (hc : vec c ∈ L) : vec b ∈ L := by
  have e : vec b = vec c + vec c - vec a := by
    funext j
    simp only [vec, Pi.sub_apply, Pi.add_apply]
    rw [← Nat.cast_add, eq, Nat.cast_add, add_comm, add_sub_cancel_right]
  rw [e]
  exact L.sub_mem (L.add_mem hc hc) ha

/-- Ordinary linear rank of the integer count vectors, regarded as real vectors. -/
def wordRank (s : Finset (Word J N)) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range fun w : ↥s => vec w.val))

/-- A midpoint-closed family of wins is spanned by one minimum-energy
representative of each parity. The number of parities bounds its rank. -/
theorem rank_le_parities (v : I → J → ℝ) (n : ℕ) :
    wordRank (wins v n) ≤ (parities (wins v n)).card := by
  classical
  let s := wins v n
  let P := parities s
  have select (p : ↥P) : ∃ w ∈ s, oddSet w.val = p.val ∧
      ∀ u ∈ s, oddSet u.val = p.val → energy w.val ≤ energy u.val := by
    obtain ⟨a, ha, ea⟩ := mem_parities.mp p.property
    let F := s.filter fun u => oddSet u.val = p.val
    obtain ⟨w, hw, hmin⟩ := exists_min_image F (fun u => energy u.val)
      ⟨a, mem_filter.mpr ⟨ha, ea⟩⟩
    obtain ⟨mem, eq⟩ := mem_filter.mp hw
    exact ⟨w, mem, eq, fun u hu eu => hmin u (mem_filter.mpr ⟨hu, eu⟩)⟩
  choose rep hs he opt using select
  let L := Submodule.span ℝ (Set.range fun p : ↥P => vec (rep p))
  have all (b : Word J n) (hb : b ∈ s) : vec b ∈ L := by
    by_contra contra
    let F := s.filter fun w => vec w ∉ L
    obtain ⟨w, hw, best⟩ := exists_min_image F (fun u => energy u.val)
      ⟨b, mem_filter.mpr ⟨hb, contra⟩⟩
    obtain ⟨win, bad⟩ := mem_filter.mp hw
    let p : ↥P := ⟨oddSet w.val, mem_parities.mpr ⟨w, win, rfl⟩⟩
    have incl : vec (rep p) ∈ L := Submodule.subset_span ⟨p, rfl⟩
    have ne : (rep p).val ≠ w.val := by
      intro eq
      exact bad ((show rep p = w from Subtype.ext eq) ▸ incl)
    obtain ⟨z, hz⟩ := midpoint_exists (u := rep p) (w := w) (he p)
    have zm : z ∈ s := by
      refine mem_wins.mpr fun i => ?_
      exact midpoint_win hz ((mem_wins.mp (hs p) i).le) (mem_wins.mp win i)
    have lt := midpoint_energy ne hz (opt p w win rfl)
    have small : vec z ∈ L := by
      by_contra hm
      exact lt.not_ge (best z (mem_filter.mpr ⟨zm, hm⟩))
    exact bad (midpoint_span hz incl small)
  have sub : Submodule.span ℝ (Set.range fun w : ↥s => vec w.val) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact all w.val w.property
  have cap : Module.finrank ℝ L ≤ P.card := by
    simpa only [Set.finrank, L, Fintype.card_coe] using (finrank_range_le_card (R := ℝ) (fun p : ↥P => vec (rep p)))
  exact (Submodule.finrank_mono sub).trans cap

/-- Each rival and each real dimension of first wins consume different
nonzero parity slots. First wins all have the same nonzero coordinate sum. -/
theorem first_rank [Fintype I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I + wordRank (wins v (N+1)) ≤ 2 ^ Fintype.card J - 1 :=
  (Nat.add_le_add_left (rank_le_parities v (N+1)) _).trans (first_parity h)

#print axioms rank_le_parities
#print axioms first_rank

end Replication.FiniteBudget
end

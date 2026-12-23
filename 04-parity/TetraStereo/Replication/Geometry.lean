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
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.BigOperators.Pi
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

/- From Missing.lean -/
/-!
# One parity is missing even if there is no actual first win

In the relaxed system, concatenating two different contacts gives a
strict win. A shortest relaxed winner cannot share a parity with any
old contact. No new win in the original system is assumed.
-/
noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ} {v : I → J → ℝ}

def joinWords (u w : Word J N) : Word J (N+N) := by
  let a := fun j => u.val j + w.val j
  have e : cost a = cost u.val + cost w.val := by simp [cost, a, sum_add_distrib]
  exact ⟨a, by have hu := u.property; have hw := w.property; omega⟩

lemma join_win {u w : Word J N} {i : I} {t : ℝ}
    (left : t ≤ avg v i u) (right : t < avg v i w) :
    t < avg v i (joinWords u w) := by
  have a := (le_div_iff₀ (pos_cost u)).mp left
  have d := (lt_div_iff₀ (pos_cost w)).mp right
  have h := add_lt_add_of_le_of_lt a d
  have costEq : cost (joinWords u w).val = cost u.val + cost w.val := by
    simp [joinWords, cost, sum_add_distrib]
  have totEq : total (v i) (joinWords u w).val = total (v i) u.val + total (v i) w.val := by
    simp [joinWords, total, Nat.cast_add, add_mul, sum_add_distrib]
  apply (lt_div_iff₀ (pos_cost (joinWords u w))).mpr
  rw [costEq, Nat.cast_add, mul_add, totEq]
  exact h

lemma relaxed_win [Nontrivial I] {b : I → ℝ} {w : I → Word J N}
    (tight : ∀ i, Contact (avg v) b i (w i)) :
    ∃ a : Word J (N+N), ∀ i, b i < avg v i a := by
  obtain ⟨i, j, ne⟩ := exists_pair_ne I
  refine ⟨joinWords (w i) (w j), fun k => ?_⟩
  by_cases kj : k = j
  · subst k
    have e : joinWords (w i) (w j) = joinWords (w j) (w i) := by
      apply Subtype.ext
      funext t
      exact Nat.add_comm _ _
    rw [e]
    exact join_win (contact_le (tight j)) ((tight i).2 j ne.symm)
  · exact join_win (contact_le (tight i)) ((tight j).2 k kj)

/-- The shortest strict win of the relaxed system contributes a missing
parity, whether or not the original strict system is feasible. -/
theorem missing_parity [Nontrivial I] {b : I → ℝ} {w : I → Word J N}
    (no : ∀ u : Word J N, ¬∀ i, b i < avg v i u)
    (tight : ∀ i, Contact (avg v) b i (w i)) :
    ∃ p : Finset J, p ≠ ∅ ∧ ∀ i, oddSet (w i).val ≠ p := by
  classical
  let S := univ.filter fun a : Word J (N+N) => ∀ i, b i < avg v i a
  obtain ⟨a, ha⟩ := relaxed_win tight
  obtain ⟨x, hx, best⟩ := exists_min_image S (fun u => cost u.val)
    ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have win := (mem_filter.mp hx).2
  have more : N < cost x.val := by
    apply lt_of_not_ge
    intro le
    exact no ⟨x.val, x.property.1, le⟩ win
  refine ⟨oddSet x.val, ?_, ?_⟩
  · intro even
    obtain ⟨z, lt, same⟩ := halve (I := I) even
    exact lt.not_ge (best z (mem_filter.mpr ⟨mem_univ _, fun i =>
      (win i).trans_eq (same v i).symm⟩))
  · intro i he
    let u : Word J (N+N) := ⟨(w i).val, (w i).property.1,
      (w i).property.2.trans (Nat.le_add_right _ _)⟩
    obtain ⟨z, hz⟩ := midpoint_exists (u := u) (w := x) he
    have hu : cost u.val ≤ N := (w i).property.2
    have hc := double_cost hz
    have lt : cost z.val < cost x.val := by omega
    apply lt.not_ge
    refine best z (mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩)
    exact midpoint_win hz (contact_le (tight i)) (win j)

/-- For two or more rivals the global parity upper bound improves by one. -/
theorem strict_parity [Fintype I] [Nontrivial I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I + 1 ≤ 2 ^ Fintype.card J - 1 := by
  classical
  obtain ⟨b, _, no, havew⟩ := contacts h
  choose w hw ne using fun i => odd_contact (havew i)
  obtain ⟨p, he, disj⟩ := missing_parity no hw
  have one : ({p} : Finset (Finset J)).card = 1 := card_singleton _
  have res := count_disjoint (s := {p}) (contact_inj no hw) ne
    (by simpa only [mem_singleton] using Ne.symm he)
    (fun i => by simpa only [mem_singleton] using disj i)
  rw [one] at res
  exact res

#print axioms missing_parity
#print axioms strict_parity

end Replication.FiniteBudget
end

/- From Descent.lean -/
section
/-!
# Parity descent for complete sets of lattice representatives

An integral half-space description need only be exact on lattice points.
Representatives covering all parities and satisfying the inequalities
bring any strict integral solution to a strict solution among the
representatives. The trace gives a simultaneous bound for every linear
cost and uniqueness at the first winning cost. The starting vector can
have signed coordinates. No dimension or cost bound is required.
-/
namespace Replication.Descent
open Finset

variable {J K I : Type*} [Fintype J] [Fintype K]

def value (c x : J → ℤ) : ℤ := ∑ j, c j * x j

def Half (y x p : J → ℤ) : Prop := ∀ j, y j + y j = x j + p j

lemma twice {c x p y : J → ℤ} (h : Half y x p) :
    value c y + value c y = value c x + value c p := by
  unfold value
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← mul_add, ← mul_add, h j]

def Covers (D : Set (J → ℤ)) : Prop :=
  ∀ x : J → ℤ, ∃ p ∈ D, ∀ j, x j % 2 = p j % 2

omit [Fintype J] in
lemma half_exists {D : Set (J → ℤ)} (cover : Covers D) (x : J → ℤ) :
    ∃ p ∈ D, ∃ y, Half y x p := by
  obtain ⟨p, hp, eq⟩ := cover x
  refine ⟨p, hp, fun j => (x j + p j) / 2, fun j => ?_⟩
  have := eq j
  dsimp
  omega

def Cuts (D : Set (J → ℤ)) (a : K → J → ℤ) (b : K → ℤ) : Prop :=
  ∀ x, x ∈ D ↔ ∀ k, value (a k) x ≤ b k

def gap (a : K → J → ℤ) (b : K → ℤ) (x : J → ℤ) : ℕ :=
  ∑ k, (value (a k) x - b k).toNat

variable {D : Set (J → ℤ)} {a : K → J → ℤ} {b : K → ℤ} {p x y q : J → ℤ}

lemma gap_decreases (cuts : Cuts D a b) (out : x ∉ D) (hp : p ∈ D)
    (mid : Half y x p) : gap a b y < gap a b x := by
  have bad : ¬ ∀ k, value (a k) x ≤ b k := mt (cuts x).mpr out
  obtain ⟨k, fail⟩ := not_forall.mp bad
  unfold gap
  apply sum_lt_sum
  · intro j _
    have side := (cuts p).mp hp j
    have := twice (c := a j) mid
    omega
  · refine ⟨k, mem_univ _, ?_⟩
    have side := (cuts p).mp hp k
    have := twice (c := a k) mid
    omega

/-- A finite sequence of parity midpoints leading from x to q. -/
inductive Trace (D : Set (J → ℤ)) (q : J → ℤ) : (J → ℤ) → Prop where
  | stop : Trace D q q
  | step {x p y : J → ℤ} (hp : p ∈ D) (mid : Half y x p)
      (rest : Trace D q y) : Trace D q x

def Strict (g : I → J → ℤ) (x : J → ℤ) : Prop := ∀ i, 0 < value (g i) x

/-- Signed parity descent. Each step at a nonrepresentative strictly
decreases the sum of the positive integral cut violations. -/
theorem descend {x : J → ℤ} {g : I → J → ℤ}
    (cover : Covers D) (cuts : Cuts D a b)
    (weak : ∀ p ∈ D, ∀ i, 0 ≤ value (g i) p) (win : Strict g x) :
    ∃ q ∈ D, Strict g q ∧ Trace D q x := by
  by_cases mem : x ∈ D
  · exact ⟨x, mem, win, Trace.stop⟩
  obtain ⟨p, hp, y, mid⟩ := half_exists cover x
  have less := gap_decreases cuts mem hp mid
  have good : Strict g y := by
    intro i
    have left := win i
    have right := weak p hp i
    have eq := twice (c := g i) mid
    omega
  obtain ⟨z, hz, ok, path⟩ := descend cover cuts weak good
  exact ⟨z, hz, ok, Trace.step hp mid path⟩
termination_by gap a b x

/-- A cost maximized on the representatives at the endpoint is
minimized there along the entire trace. -/
theorem Trace.minimum (path : Trace D q x) (c : J → ℤ)
    (maximal : ∀ p ∈ D, value c p ≤ value c q) : value c q ≤ value c x := by
  induction path with
  | stop => exact le_rfl
  | @step x p y hp mid _ ih =>
    have h := maximal p hp
    have eq := twice (c := c) mid
    omega

theorem Trace.unique (path : Trace D q x) (c : J → ℤ)
    (maximal : ∀ p ∈ D, p ≠ q → value c p < value c q)
    (afford : value c x ≤ value c q) : x = q := by
  have le : ∀ p ∈ D, value c p ≤ value c q := by
    intro p hp
    by_cases e : p = q
    · exact le_of_eq (congrArg (value c) e)
    · exact (maximal p hp e).le
  induction path with
  | stop => rfl
  | @step x p y hp mid tail ih =>
    have bound := tail.minimum c le
    have eq := twice (c := c) mid
    have ep : p = q := by
      by_contra ne
      have := maximal p hp ne
      omega
    subst p
    have ey := ih (by omega)
    subst y
    funext j
    have := mid j
    omega

#print axioms descend
#print axioms Trace.minimum
#print axioms Trace.unique

variable {g : I → J → ℤ}

/-- The strict endpoint, if unique on D, determines a trace from every strict win. -/
theorem endpoint (cover : Covers D) (cuts : Cuts D a b)
    (weak : ∀ p ∈ D, ∀ i, 0 ≤ value (g i) p)
    (only : ∀ p ∈ D, Strict g p → p = q)
    (win : Strict g x) : Trace D q x := by
  obtain ⟨z, hz, good, path⟩ := descend cover cuts weak win
  exact (only z hz good) ▸ path

/-- A unique strict endpoint maximizing the cost beats every other
strictly winning signed lattice vector on cost. -/
theorem firstWin (cover : Covers D) (cuts : Cuts D a b)
    (weak : ∀ p ∈ D, ∀ i, 0 ≤ value (g i) p)
    (only : ∀ p ∈ D, Strict g p → p = q)
    (top : Strict g q) {c : J → ℤ}
    (maximal : ∀ p ∈ D, p ≠ q → value c p < value c q)
    (afford : value c x ≤ value c q) : Strict g x ↔ x = q := by
  refine ⟨fun win => ?_, fun eq => eq.symm ▸ top⟩
  exact (endpoint cover cuts weak only win).unique c maximal afford

/-! Integer priorities remove all ties at once on a finite cost interval. -/

def adjust (L : ℤ) (g c : J → ℤ) (u : ℤ) : J → ℤ :=
  fun j => L * g j - u * c j

lemma value_adjust (L : ℤ) (g c x : J → ℤ) (u : ℤ) :
    value (adjust L g c u) x = L * value g x - u * value c x := by
  unfold value adjust
  simp only [sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

variable {f h c : J → ℤ} {u v L : ℤ}

theorem strictify (scale : 0 < L) (weight : 0 < u * value c x)
    (small : u * value c x < L) :
    (0 < value h x → 0 < value (adjust L h c u) x) ∧
    (value h x ≤ 0 → value (adjust L h c u) x < 0) := by
  rw [value_adjust]
  constructor
  · intro good
    have aux := mul_le_mul_of_nonneg_left (show 1 ≤ value h x by omega) scale.le
    rw [mul_one] at aux
    omega
  · intro bad
    have aux := mul_nonpos_of_nonneg_of_nonpos scale.le bad
    omega

/-- Two different priorities give a strict order even for equal old scores. -/
theorem distinct (scale : 0 < L) (pos : 0 < value c x)
    (left : 0 ≤ u * value c x) (lt : u * value c x < L)
    (right : 0 ≤ v * value c x) (rt : v * value c x < L) (ne : u ≠ v) :
    value (adjust L f c u) x ≠ value (adjust L h c v) x := by
  rw [value_adjust, value_adjust]
  intro eq
  rcases lt_trichotomy (value f x) (value h x) with l | e | r
  · have aux := mul_le_mul_of_nonneg_left (show value f x + 1 ≤ value h x by omega) scale.le
    rw [mul_add, mul_one] at aux
    omega
  · rw [e] at eq
    have same : u * value c x = v * value c x := by omega
    exact ne (mul_right_cancel₀ pos.ne' same)
  · have aux := mul_le_mul_of_nonneg_left (show value h x + 1 ≤ value f x by omega) scale.le
    rw [mul_add, mul_one] at aux
    omega

#print axioms endpoint
#print axioms firstWin
#print axioms strictify
#print axioms distinct

/-- With the private cuts shifted by positive priorities, a weak
win of positive cost up to the specified exit is precisely the exit.
Every comparison there is strict. -/
theorem adjusted_exit (cover : Covers D) (cuts : Cuts D a b)
    (weak : ∀ p ∈ D, ∀ i, 0 ≤ value (g i) p)
    (only : ∀ p ∈ D, Strict g p → p = q)
    (top : Strict g q)
    (maximal : ∀ p ∈ D, p ≠ q → value c p < value c q)
    (afford : value c x ≤ value c q)
    {w : I → ℤ} (scale : 0 < L)
    (good : ∀ i, 0 < w i * value c x ∧ w i * value c x < L) :
    (∀ i, 0 ≤ value (adjust L (g i) c (w i)) x) ↔
      x = q ∧ ∀ i, 0 < value (adjust L (g i) c (w i)) x := by
  constructor
  · intro ok
    have old : Strict g x := by
      intro i
      exact lt_of_not_ge fun nonpos => (ok i).not_gt
        ((strictify scale (good i).1 (good i).2).2 nonpos)
    exact ⟨(firstWin cover cuts weak only top maximal afford).mp old,
      fun i => (strictify scale (good i).1 (good i).2).1 (old i)⟩
  · exact fun h i => (h.2 i).le

#print axioms adjusted_exit

end Replication.Descent
end

/- From Fourteen.lean -/
section
/-!
# A sharp four-probe construction

A fixed list of sixteen count vectors is the set of integral points of
a polytope given here by fifteen inequalities. Fourteen integer gains
give the private contacts. The signed descent theorem applied to this
list bounds every coordinate of every strict win from below. An
integral shear therefore prescribes infinitely many exit times.
-/
namespace Replication.Fourteen
open Replication.Descent
abbrev P := Fin 4 → ℤ

def row (a b c d : ℤ) : P := ![a, b, c, d]

def digits : Fin 16 → P :=
  ![row 7 4 2 6, row 8 5 2 7, row 10 7 3 9, row 10 7 3 8,
    row 6 4 1 5, row 10 6 3 8, row 8 5 2 6, row 9 6 2 7,
    row 7 5 2 6, row 9 6 3 8, row 11 6 3 9, row 11 7 2 9,
    row 11 7 3 8, row 6 4 2 5, row 11 7 3 9, row 0 0 0 0]

def contacts (i : Fin 14) : P := digits (i.castLE (by decide))
def q : P := digits 14
def D : Set P := Set.range digits

def gain : Fin 14 → P :=
  ![row 2 3 (-1) (-4), row 5 2 3 (-8), row 4 (-1) 1 (-4),
    row 1 (-4) (-2) 3, row 0 (-1) 4 0, row (-4) 5 (-10) 5,
    row (-13) 8 8 8, row 0 (-8) 3 6, row 4 (-6) 1 0,
    row 3 1 (-3) (-3), row (-3) 4 0 1, row (-10) 7 8 5,
    row (-1) (-1) (-2) 3, row 0 0 (-5) 2]

def panel : Fin 15 → P :=
  ![row (-1) 0 1 1, row 1 0 0 (-1), row (-1) 1 (-1) 1, row 0 1 1 (-1),
    row 1 0 (-1) (-1), row (-1) 0 0 1, row 1 (-1) 1 (-1), row 0 (-1) (-1) 1,
    row 1 1 1 1, row (-3) 0 (-2) 4, row (-1) 3 (-1) (-1),
    row (-2) (-1) 0 3, row (-1) 2 4 (-2), row 1 (-1) 4 (-2), row 9 (-6) (-6) (-5)]

def cap : Fin 15 → ℤ := ![2,3,3,2, 0,0,0,0, 30,0,0,0,0,0,0]

def dot (r x : P) := r 0 * x 0 + r 1 * x 1 + r 2 * x 2 + r 3 * x 3

theorem val4 (r x : P) : value r x = dot r x := by
  simp only [value, dot, Fin.sum_univ_succ]
  simp [add_assoc]

set_option maxHeartbeats 1000000 in
lemma digits_ok : ∀ i j, dot (panel j) (digits i) ≤ cap j := by decide

set_option maxHeartbeats 1000000 in
theorem signs : ∀ i j, dot (gain i) (digits j) =
    0 ∧ (i.val = j.val ∨ j.val = 15) ∨
    0 < dot (gain i) (digits j) ∧ i.val ≠ j.val ∧ j.val ≠ 15 := by decide

set_option maxHeartbeats 1000000 in
lemma parities : ∀ a b c d : Fin 2, ∃ i : Fin 16, ∀ j,
    row (↑a.val) (↑b.val) (↑c.val) (↑d.val) j = digits i j % 2 := by decide

def forward (a b c u : ℤ) : P :=
  row (2*a+4*b+c-u) (a+2*b+c) (a+b) (2*a+3*b+c-u)

def keep (a b c u : ℤ) : Prop :=
  6*a+10*b+3*c-2*u ≤ 30 ∧ 0 ≤ 2*b-c+u ∧ 0 ≤ 2*a+2*b-c-2*u ∧
  0 ≤ -a+b+u ∧ 0 ≤ 2*b+c-3*u ∧ 0 ≤ -a+2*c-u ∧ 0 ≤ 4*a-3*b+2*c+4*u

instance (a b c u : ℤ) : Decidable (keep a b c u) := by unfold keep; infer_instance

set_option maxHeartbeats 2000000 in
lemma box : ∀ (a : Fin 3) (b c : Fin 4) (u : Fin 3),
    keep a.val b.val c.val u.val →
    ∃ i : Fin 16, ∀ j, digits i j = forward a.val b.val c.val u.val j := by decide

#print axioms signs
#print axioms box

def rem2 (x : ℤ) : Fin 2 := ⟨(x % 2).toNat, by omega⟩

theorem covered : Covers D := by
  intro x
  obtain ⟨i, hi⟩ := parities (rem2 (x 0)) (rem2 (x 1)) (rem2 (x 2)) (rem2 (x 3))
  refine ⟨digits i, ⟨i,rfl⟩, fun j => ?_⟩
  rw [← hi j]
  fin_cases j <;> simp [rem2, row] <;> omega

lemma classify (x : P) (h : ∀ j, value (panel j) x ≤ cap j) : x ∈ D := by
  let a := -x 0 + x 2 + x 3
  let b := x 0 - x 3
  let c := -x 0 + x 1 - x 2 + x 3
  let u := x 1 + x 2 - x 3
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  have h9 := h 9
  have h10 := h 10
  have h11 := h 11
  have h12 := h 12
  have h13 := h 13
  have h14 := h 14
  simp [val4, dot, panel, row, cap] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have bound : 0 ≤ a ∧ a < 3 ∧ 0 ≤ b ∧ b < 4 ∧ 0 ≤ c ∧ c < 4 ∧ 0 ≤ u ∧ u < 3 := by
    dsimp [a,b,c,u]
    omega
  have good : keep a b c u := by
    unfold keep
    dsimp [a,b,c,u]
    omega
  have za : (a.toNat : ℤ) = a := by omega
  have zb : (b.toNat : ℤ) = b := by omega
  have zc : (c.toNat : ℤ) = c := by omega
  have zu : (u.toNat : ℤ) = u := by omega
  have k := box ⟨a.toNat, by omega⟩ ⟨b.toNat, by omega⟩ ⟨c.toNat, by omega⟩ ⟨u.toNat, by omega⟩
  rw [za, zb, zc, zu] at k
  obtain ⟨i, hi⟩ := k good
  refine ⟨i, funext fun j => ?_⟩
  rw [hi]
  fin_cases j <;> simp [forward, row, a,b,c,u] <;> ring

theorem cut_exact : Cuts D panel cap := by
  intro x
  constructor
  · rintro ⟨i,rfl⟩ j
    rw [val4]
    exact digits_ok i j
  · exact classify x

#print axioms cut_exact
#print axioms covered

lemma all_weak : ∀ x ∈ D, ∀ i, 0 ≤ value (gain i) x := by
  rintro _ ⟨j,rfl⟩ i
  rw [val4]
  rcases signs i j with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

lemma only_q : ∀ x ∈ D, Strict gain x → x = q := by
  rintro _ ⟨j,rfl⟩ win
  by_cases small : j.val < 14
  · let i : Fin 14 := ⟨j.val, small⟩
    have pos := win i
    rw [val4] at pos
    rcases signs i j with ⟨e, _⟩ | ⟨_, ne, _⟩
    · omega
    · exact False.elim (ne rfl)
  have pos := win 0
  rw [val4] at pos
  rcases signs 0 j with ⟨e, _⟩ | ⟨_, _, ne⟩
  · omega
  · have hj : j = 14 := by omega
    exact congrArg digits hj

lemma win_q : Strict gain q := by
  intro i
  rw [val4]
  have test : ∀ j, 0 < dot (gain j) q := by decide
  exact test i

lemma private_signs (i j : Fin 14) :
    (i = j → value (gain i) (contacts j) = 0) ∧
    (i ≠ j → 0 < value (gain i) (contacts j)) := by
  rw [val4]
  have test : ∀ i j, (i = j → dot (gain i) (contacts j) = 0) ∧
      (i ≠ j → 0 < dot (gain i) (contacts j)) := by decide
  exact test i j

def axis (j : Fin 4) : P := fun k => if k = j then 1 else 0

lemma read_axis (j : Fin 4) (x : P) : value (axis j) x = x j := by
  simp [value, axis]

/-- Every strictly winning count vector dominates q in every coordinate. -/
theorem coordinate_minimum {x : P} (win : Strict gain x) : ∀ j, q j ≤ x j := by
  have path := endpoint covered cut_exact all_weak only_q win
  have check : ∀ i j, digits i j ≤ q j := by decide
  intro j
  have e := path.minimum (axis j) (by
    rintro _ ⟨i,rfl⟩
    simpa only [read_axis] using check i j)
  simpa only [read_axis] using e

#print axioms coordinate_minimum

def ones : P := row 1 1 1 1
def len (x : P) := value ones x

lemma length4 (x : P) : len x = x 0 + x 1 + x 2 + x 3 := by
  simp [len, val4, dot, ones, row]

variable (a b c : ℕ)

def tilt (x : P) : ℤ := a * x 0 + b * x 1 + c * x 2

def move (x : P) : P := row (x 0) (x 1) (x 2) (x 3 + tilt a b c x)
def back (x : P) : P := row (x 0) (x 1) (x 2) (x 3 - tilt a b c x)
def shifted (g : P) : P :=
  row (g 0 - a * g 3) (g 1 - b * g 3) (g 2 - c * g 3) (g 3)

lemma shift_eq (g x : P) :
    value (shifted a b c g) x = value g (back a b c x) := by
  simp [val4, dot, shifted, back, row, tilt]
  ring

lemma back_move (x : P) : back a b c (move a b c x) = x := by
  funext j
  fin_cases j <;> simp [back, move, row, tilt]

lemma move_back (x : P) : move a b c (back a b c x) = x := by
  funext j
  fin_cases j <;> simp [back, move, row, tilt]

lemma tilt_mono {x y : P} (h : ∀ j, x j ≤ y j) :
    tilt a b c x ≤ tilt a b c y := by
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (h 0) (Int.natCast_nonneg _))
    (mul_le_mul_of_nonneg_left (h 1) (Int.natCast_nonneg _)))
    (mul_le_mul_of_nonneg_left (h 2) (Int.natCast_nonneg _))

lemma move_mono {x y : P} (h : ∀ j, x j ≤ y j) :
    ∀ j, move a b c x j ≤ move a b c y j := by
  intro j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 2
  · exact add_le_add (h 3) (tilt_mono a b c h)

lemma move_pos {x : P} (pos : ∀ j, 0 < x j) :
    ∀ j, 0 < move a b c x j := by
  have aux := tilt_mono a b c (x := fun _ => 0) (y := x) (fun j => (pos j).le)
  have nn : 0 ≤ tilt a b c x := by simpa [tilt] using aux
  intro j
  fin_cases j
  · exact pos 0
  · exact pos 1
  · exact pos 2
  · exact add_pos_of_pos_of_nonneg (pos 3) nn

def T : ℤ := 30 + 11 * (a : ℤ) + 7 * b + 3 * c

lemma cost_q : len (move a b c q) = T a b c := by
  change len (move a b c (row 11 7 3 9)) = _
  simp [length4, move, row, tilt, T]
  ring

lemma cost_private (i : Fin 14) :
    (∀ j, 0 < move a b c (contacts i) j) ∧
    0 < len (move a b c (contacts i)) ∧ len (move a b c (contacts i)) < T a b c := by
  have ok : ∀ i, (∀ j, 0 < contacts i j) ∧ (∀ j, contacts i j ≤ q j) ∧
      dot ones (contacts i) < dot ones q := by decide
  have pos := move_pos a b c (ok i).1
  refine ⟨pos, ?_, ?_⟩
  · rw [length4]
    exact add_pos (add_pos (add_pos (pos 0) (pos 1)) (pos 2)) (pos 3)
  · rw [← cost_q]
    have le := tilt_mono a b c (ok i).2.1
    have lt : len (contacts i) < len q := by simpa only [len, val4] using (ok i).2.2
    simp only [length4] at lt ⊢
    simp [move, row]
    omega

def priority (i : Fin 14) : ℤ := i.val + 1
def mult : ℤ := 14 * T a b c + 1
def score (i : Fin 14) : P := adjust (mult a b c) (shifted a b c (gain i)) ones (priority i)

lemma interval (i : Fin 14) {x : P} (p : 0 < len x) (le : len x ≤ T a b c) :
    0 < priority i * value ones x ∧ priority i * value ones x < mult a b c := by
  change 0 < priority i * len x ∧ priority i * len x < mult a b c
  have ip : 0 < priority i := by unfold priority; omega
  have il : priority i ≤ 14 := by unfold priority; omega
  have aux := mul_le_mul_of_nonneg_right il p.le
  exact ⟨mul_pos ip p, by unfold mult; omega⟩

lemma comparison (i : Fin 14) {x : P} (p : 0 < len x) (le : len x ≤ T a b c) :
    (0 < value (gain i) (back a b c x) → 0 < value (score a b c i) x) ∧
    (value (gain i) (back a b c x) ≤ 0 → value (score a b c i) x < 0) := by
  have ok := interval a b c i p le
  have scale : 0 < mult a b c := by unfold mult; omega
  rw [← shift_eq]
  exact strictify scale ok.1 ok.2

/-- Fourteen rivals with positive physical private counts, strict
private comparisons, no pairwise ties on any nonempty affordable
word, and a unique first win at length 30 + 11a + 7b + 3c. -/
theorem fourteen :
    let G := score a b c
    let W := move a b c q
    let V := fun i => move a b c (contacts i)
    (∀ j, 0 < W j) ∧ len W = T a b c ∧ Strict G W ∧
    (∀ i, (∀ j, 0 < V i j) ∧ 0 < len (V i) ∧ len (V i) < T a b c ∧
      value (G i) (V i) < 0 ∧ ∀ j, j ≠ i → 0 < value (G j) (V i)) ∧
    (∀ x, 0 < len x → len x ≤ T a b c →
      (∀ i, value (G i) x ≠ 0) ∧ Function.Injective (fun i => value (G i) x) ∧
      ((∀ i, 0 ≤ value (G i) x) → x = W)) := by
  dsimp only
  have tp : 0 < T a b c := by unfold T; omega
  have length := cost_q a b c
  have pos : 0 < len (move a b c q) := tp.trans_eq length.symm
  refine ⟨move_pos a b c (by decide), length, ?_, ?_, ?_⟩
  · intro i
    apply (comparison a b c i pos length.le).1
    rw [back_move]
    exact win_q i
  · intro i
    obtain ⟨hp, low, lt⟩ := cost_private a b c i
    refine ⟨hp, low, lt, (comparison a b c i low lt.le).2 ?_, fun j ne =>
      (comparison a b c j low lt.le).1 ?_⟩
    · rw [back_move]
      exact ((private_signs i i).1 rfl).le
    · rw [back_move]
      exact (private_signs j i).2 ne
  · intro x hx le
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have h := comparison a b c i hx le
      rcases lt_or_ge 0 (value (gain i) (back a b c x)) with lt | ge
      · exact (h.1 lt).ne'
      · exact (h.2 ge).ne
    · intro i j eq
      by_contra ne
      have pi := interval a b c i hx le
      have pj := interval a b c j hx le
      have nj : priority i ≠ priority j := by unfold priority; omega
      exact distinct (by omega) hx pi.1.le pi.2 pj.1.le pj.2 nj eq
    · intro ok
      have win : Strict gain (back a b c x) := by
        intro i
        exact lt_of_not_ge fun h => (ok i).not_gt ((comparison a b c i hx le).2 h)
      have bound := move_mono a b c (coordinate_minimum win)
      rw [move_back] at bound
      have hlen : len x ≤ len (move a b c q) := le.trans_eq length.symm
      rw [length4, length4] at hlen
      have b0 := bound 0
      have b1 := bound 1
      have b2 := bound 2
      have b3 := bound 3
      funext j
      fin_cases j <;> simp <;> omega

#print axioms fourteen

end Replication.Fourteen
end

module
public import TetraStereo.Replication.Bounds
@[expose] public section
/-!
# Graviterra · Extremal weight placements and unbounded delay ratios on odd cycles
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
namespace Replication.GraphMargin.SecondCycle
open Finset
universe v

private theorem sum_five (a : Fin 5 → ℕ) :
    ∑ i, a i = a 0 + (a 1 + (a 2 + (a 3 + a 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def graph : Graph (Fin 5) where
  q := ![![0,2,0,0,6], ![2,0,3,0,0], ![0,3,0,4,0],
         ![0,0,4,0,5], ![6,0,0,5,0]]
  symm := by decide +kernel
  diag := by decide +kernel

def order : Fin 5 → ℕ := ![0,2,3,1,4]
def counts : Fin 5 → ℕ := ![1,3,14,1,12]

theorem entries (i : Fin 5) : paths graph order i = counts i := by
  let stepAt (s : Fin 5) := 1 + ∑ j, if order j < order s then graph.q s j * counts j else 0
  have he : ∀ s, stepAt s = counts s := by
    simp only [stepAt, sum_five]
    decide +kernel
  induction i using (measure order).wf.induction with
  | h i ih =>
    rw [paths, ← he i]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : order j < order i
    · rw [dite_eq_left e, ite_eq_left e, ih j e]
    · simp [e]

theorem lower {J : Type v} [Fintype J] (g : Fin 5 → J → ℝ) (hg : Legal graph g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) : 31 ≤ ∑ j, w j := by
  have cycle : OddCycle (n := 1) graph := by unfold OddCycle; decide +kernel
  have h := delay_turn_bound graph graph (fun _ _ h => h) cycle.nonbipartite
    6 (by decide +kernel) g hg w hw
  have cost : 2 * Fintype.card (Fin 5) + (∑ i, ∑ j, graph.q i j) + 2 * 6 = 62 := by
    simp only [sum_five, Fintype.card_fin]
    decide +kernel
  omega

theorem example_value : Function.Injective order ∧ (∑ i, counts i) = 31 ∧
    Legal graph (gains (ordered graph order)) ∧
    ∀ i, ∑ j, gains (ordered graph order) i j * (counts j : ℝ) = 1 := by
  have hi : ∀ i j, order i = order j → i = j := by decide +kernel
  refine ⟨fun i j => hi i j, by rw [sum_five]; decide +kernel, ?_, ?_⟩
  · exact legal_gains (order_form graph order (fun i j => hi i j))
  · intro i
    have eq : (fun a b : Fin 5 => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin 5)) := Subsingleton.elim _ _
    have totals := unit_totals graph order i
    rw [eq] at totals
    simpa only [entries] using totals

#print axioms entries
#print axioms lower
#print axioms example_value
end Replication.GraphMargin.SecondCycle
namespace Graviterra.Delay
open Finset Replication.GraphMargin
theorem consecutive_cycle :
    let q : Fin 5 → Fin 5 → ℕ :=
      ![![0,2,0,0,6], ![2,0,3,0,0], ![0,3,0,4,0], ![0,0,4,0,5], ![6,0,0,5,0]]
    let legal (J : Type) [Fintype J] (g : Fin 5 → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let w : Fin 5 → ℕ := ![1,3,14,1,12]
    (∃ g : Fin 5 → Fin 5 → ℝ, legal (Fin 5) g ∧
      (∑ j, w j) = 31 ∧ ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
    (∀ (J : Type) [Fintype J] (g : Fin 5 → J → ℝ), legal J g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → 31 ≤ ∑ j, w j) := by
  intro q legal w
  obtain ⟨_,h,hg,tot⟩ := SecondCycle.example_value
  refine ⟨⟨_,⟨hg.cap,hg.single,hg.block⟩,h,tot⟩,?_⟩
  intro J _ g lg w hw
  exact SecondCycle.lower g ⟨lg.1,lg.2.1,lg.2.2⟩ w hw

#print axioms consecutive_cycle
end Graviterra.Delay

/-!
# Graviterra · Rearrangement of edge weights on odd cycles

The weight at position i belongs to the edge from i to its successor.
Every placement of the same multiset has the same linear cost. We determine
the two extremal values of the remaining adjacent-product term.
-/
namespace Graviterra.Delay
open Finset Replication.GraphMargin

namespace RingOrder

abbrev V (n : ℕ) := Fin (2*n+3)
variable {n : ℕ}

def step (i : V n) : V n := ⟨(i.val + 1) % (2*n+3), Nat.mod_lt _ (by omega)⟩
def prev (i : V n) : V n := ⟨if i.val = 0 then 2*n+2 else i.val - 1, by split <;> omega⟩

theorem step_val (i : V n) : (step i).val = if i.val = 2*n+2 then 0 else i.val+1 := by
  unfold step
  dsimp
  split
  · rw [show i.val+1 = 2*n+3 by omega, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem prev_val (i : V n) : (prev i).val = if i.val = 0 then 2*n+2 else i.val-1 := rfl

theorem step_prev (i : V n) : step (prev i) = i := by
  simp only [Fin.ext_iff, step_val, prev_val]
  split_ifs <;> omega

theorem prev_step (i : V n) : prev (step i) = i := by
  apply Fin.ext
  rw [prev_val, step_val]
  by_cases last : i.val = 2*n+2
  · rw [ite_eq_left last, ite_eq_left rfl, last]
  · rw [ite_eq_right last, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem step_ne (i : V n) : step i ≠ i := by
  simp only [ne_eq, Fin.ext_iff, step_val]
  split <;> omega

theorem prev_ne_step (i : V n) : prev i ≠ step i := by
  simp only [ne_eq, Fin.ext_iff, step_val, prev_val]
  split_ifs <;> omega

theorem eq_prev (i j : V n) : step j = i ↔ j = prev i :=
  ⟨fun h => (prev_step j).symm.trans (congrArg prev h), fun h => h ▸ step_prev i⟩

def ring (b : V n → ℕ) : Graph (V n) where
  q i j := (if step i = j then b i else 0) + (if step j = i then b j else 0)
  symm _ _ := Nat.add_comm _ _
  diag i := by simp [step_ne]

theorem ring_odd (b : V n → ℕ) (pos : ∀ i, 0 < b i) : OddCycle (ring b) := by
  intro i j
  have pi := pos i
  have pj := pos j
  simp only [ring, Fin.ext_iff, step_val]
  split_ifs <;> omega

theorem ring_mass (b : V n → ℕ) :
    (∑ i, ∑ j, (ring b).q i j) = 2 * ∑ i, b i := by
  simp only [ring, sum_add_distrib]
  rw [sum_comm (f := fun i j => if step j = i then b j else 0)]
  simp [two_mul]

theorem ring_left (b : V n → ℕ) (i : V n) : (ring b).q i (prev i) = b (prev i) := by
  simp [ring, step_prev, (prev_ne_step i).symm]

theorem ring_right (b : V n → ℕ) (i : V n) : (ring b).q i (step i) = b i := by
  simp [ring, eq_prev i (step i), (prev_ne_step i).symm]

theorem ring_product (b : V n → ℕ) (i j k : V n)
    (ne : j ≠ k) (u : 0 < (ring b).q i j) (v : 0 < (ring b).q i k) :
    (ring b).q i j * (ring b).q i k = b (prev i) * b i := by
  have adj (s : V n) (hs : 0 < (ring b).q i s) : s = prev i ∨ s = step i := by
    by_contra! h
    simp [ring, (eq_prev i s).not.mpr h.1, Ne.symm h.2] at hs
  rcases adj j u with rfl|rfl <;> rcases adj k v with rfl|rfl
  · exact (ne rfl).elim
  · rw [ring_left, ring_right]
  · rw [ring_left, ring_right, Nat.mul_comm]
  · exact (ne rfl).elim

/-- Index r runs from zero to n. These are the candidate bottleneck products. -/
def pair (a : V n → ℕ) (r : Fin (n+1)) : ℕ :=
  a ⟨r.val, by omega⟩ * a ⟨2*n+1-r.val, by omega⟩

def zig (i : V n) : V n :=
  ⟨if i.val % 2 = 0 then 2*n+2 - i.val / 2 else i.val / 2, by split <;> omega⟩

theorem zig_inj : Function.Injective (zig (n := n)) := by
  intro i j h
  simp only [zig, Fin.ext_iff] at h ⊢
  split_ifs at h <;> omega

theorem zig_bound (a : V n → ℕ) (ha : Monotone a) (i : V n) :
    ∃ r : Fin (n+1), pair a r ≤ a (zig i) * a (zig (step i)) := by
  by_cases last : i.val = 2*n+2
  · refine ⟨⟨n, by omega⟩, Nat.mul_le_mul (ha ?_) (ha ?_)⟩ <;>
      simp only [Fin.le_def, zig, step_val] <;> split_ifs <;> omega
  by_cases even : i.val % 2 = 0
  · rw [Nat.mul_comm (a (zig i))]
    refine ⟨⟨i.val / 2, by omega⟩, Nat.mul_le_mul (ha ?_) (ha ?_)⟩ <;>
      simp only [Fin.le_def, zig, step_val] <;> split_ifs <;> omega
  · refine ⟨⟨i.val / 2, by omega⟩, Nat.mul_le_mul (ha ?_) (ha ?_)⟩ <;>
      simp only [Fin.le_def, zig, step_val] <;> split_ifs <;> omega

/-- On an odd cycle, walking forward by two edges n+2 times reaches the
successor. Thus a subset invariant under two steps is closed under one. -/
theorem advance (P : V n → Prop) (two : ∀ x, P x → P (step (step x)))
    (x : V n) (hx : P x) : P (step x) := by
  let atPos (t : ℕ) : V n := ⟨t % (2*n+3), Nat.mod_lt _ (by omega)⟩
  have forward (t : ℕ) : step (atPos t) = atPos (t+1) := by
    apply Fin.ext
    exact Nat.mod_add_mod t (2*n+3) 1
  have walk (k : ℕ) : P (atPos (x.val+2*k)) := by
    induction k with
    | zero =>
      have start : atPos (x.val+2*0) = x := by
        apply Fin.ext
        simpa [atPos] using Nat.mod_eq_of_lt x.isLt
      exact start.symm ▸ hx
    | succ k ih =>
      have h := two _ ih
      rw [forward, forward, show x.val+2*k+1+1 = x.val+2*(k+1) by omega] at h
      exact h
  have last : atPos (x.val+2*(n+2)) = step x := by
    apply Fin.ext
    change (x.val+2*(n+2)) % (2*n+3) = (x.val+1) % (2*n+3)
    rw [show x.val+2*(n+2) = (x.val+1)+(2*n+3) by omega, Nat.add_mod_right]
  exact last ▸ walk (n+2)

/-- The bottom r+1 ranks cannot have all their neighbours among the top
r+1 ranks. Otherwise the predecessor map would biject the two sets,
forcing the bottom ranks to be closed under two steps. -/
theorem bottleneck (a : V n → ℕ) (ha : Monotone a) (p : Equiv.Perm (V n))
    (r : Fin (n+1)) :
    ∃ i, a (p i) * a (p (step i)) ≤ pair a r := by
  by_contra! bad
  let small (x : V n) := (p x).val ≤ r.val
  let large (x : V n) := 2*n+1-r.val < (p x).val
  have nextLarge (x : V n) (h : small x) : large (step x) := by
    apply lt_of_not_ge
    intro le
    exact (bad x).not_ge (Nat.mul_le_mul (ha h) (ha le))
  have prevLarge (x : V n) (h : small x) : large (prev x) := by
    apply lt_of_not_ge
    intro le
    have bad' := bad (prev x)
    rw [step_prev, Nat.mul_comm (a (p (prev x)))] at bad'
    exact bad'.not_ge (Nat.mul_le_mul (ha h) (ha le))
  let low (k : Fin (r.val+1)) : V n := p.symm ⟨k.val, by omega⟩
  have lowVal (k : Fin (r.val+1)) : (p (low k)).val = k.val := by
    simp [low]
  have lowSmall (k : Fin (r.val+1)) : small (low k) := by
    unfold small
    rw [lowVal]
    omega
  let f (k : Fin (r.val+1)) : Fin (r.val+1) :=
    ⟨2*n+2 - (p (prev (low k))).val, by
      have h := prevLarge (low k) (lowSmall k)
      unfold large at h
      omega⟩
  have inj : Function.Injective f := by
    intro k l h
    have e : p (prev (low k)) = p (prev (low l)) := by
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp only [f] at hv
      omega
    have z := congrArg step (p.injective e)
    rw [step_prev, step_prev] at z
    apply Fin.ext
    rw [← lowVal k, ← lowVal l, z]
  have nextSmall (x : V n) (hx : large x) : small (step x) := by
    unfold large at hx
    obtain ⟨k, hk⟩ := Finite.surjective_of_injective inj
      ⟨2*n+2 - (p x).val, by omega⟩
    have e : p (prev (low k)) = p x := by
      apply Fin.ext
      have hv := congrArg Fin.val hk
      dsimp only [f] at hv
      omega
    rw [← p.injective e, step_prev]
    exact lowSmall _
  let z : Fin (r.val+1) := ⟨0, by omega⟩
  have both := advance small (fun x h => nextSmall _ (nextLarge x h)) (low z) (lowSmall z)
  have other := nextLarge (low z) (lowSmall z)
  unfold small at both
  unfold large at other
  omega


theorem smallest (a : V n → ℕ) (ha : Monotone a) (i j : V n) (hne : i ≠ j) :
    a ⟨0, by omega⟩ * a ⟨1, by omega⟩ ≤ a i * a j := by
  have hval : i.val ≠ j.val := fun q => hne (Fin.ext q)
  by_cases h : j.val = 0
  · rw [Nat.mul_comm (a i)]
    apply Nat.mul_le_mul <;> apply ha <;> simp only [Fin.le_def] <;> omega
  · apply Nat.mul_le_mul <;> apply ha <;> simp only [Fin.le_def] <;> omega

theorem exact_delay (a : V n → ℕ) (pos : ∀ i, 0 < a i) (p : Equiv.Perm (V n)) :
    let G := ring (fun i => a (p i))
    let L := 2*n+3 + ∑ i, a i
    let prod := fun i => a (p i) * a (p (step i))
    ∃ d : ℕ, (∃ i, d = L + prod i) ∧ (∀ j, d ≤ L + prod j) ∧
      (∃ (g : V n → V n → ℝ) (w : V n → ℕ), Legal G g ∧ (∑ j, w j) = d ∧
        ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
      (∀ (J : Type) [Fintype J] (g : V n → J → ℝ), Legal G g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → d ≤ ∑ j, w j) := by
  intro G L prod
  let b := fun i => a (p i)
  have bp : ∀ i, 0 < b i := fun i => pos (p i)
  obtain ⟨m, j, k, f, ne, u, v, least, _, count, legal, scores, bound⟩ :=
    odd_cycle_delay.{0} G (ring_odd b bp)
  have mass : (∑ i, ∑ j, G.q i j) = 2 * ∑ i, a i := by
    rw [show G = ring b from rfl, ring_mass, Fintype.sum_equiv p b a (fun _ => rfl)]
  have price : G.q m j * G.q m k = prod (prev m) := by
    rw [show G = ring b from rfl, ring_product b m j k ne u v]
    simp only [prod, step_prev, b]
  rw [mass, price] at count
  have cost : (∑ i, paths G f i) = L + prod (prev m) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [count, Nat.mul_add 2 L, show 2 * L = _ from Nat.mul_add 2 (2*n+3) (∑ i, a i)]
  refine ⟨∑ i, paths G f i, ⟨prev m, ?_⟩, ?_, ⟨_, _, legal, rfl, scores⟩,
    fun _ _ g hg w hw => bound g hg w hw⟩
  · exact cost
  · intro i
    have il : 0 < G.q (step i) i := by
      rw [G.symm]
      exact (ring_right b i).symm ▸ bp i
    have ir : 0 < G.q (step i) (step (step i)) := by
      rw [show G = ring b from rfl, ring_right]
      exact bp _
    have different : i ≠ step (step i) := by
      simpa only [prev_step] using prev_ne_step (step i)
    have h := least (step i) i (step (step i)) different il ir
    rw [price, show G = ring b from rfl, ring_product b _ _ _ different il ir, prev_step] at h
    change prod (prev m) ≤ prod i at h
    rw [cost]
    exact Nat.add_le_add_left h _

end RingOrder
open RingOrder

/-- Every positive integer multiset of odd size at least three has exact
minimum and maximum strict delay over all cyclic placements. Ranks start at
zero. The maximizing arrangement places the largest remaining weight first,
then the smallest remaining weight, and repeats. -/
theorem odd_cycle_rearrangement (n : ℕ) (a : Fin (2*n+3) → ℕ)
    (ha : Monotone a) (pos : ∀ i, 0 < a i) :
    let s (i : Fin (2*n+3)) : Fin (2*n+3) :=
      ⟨(i.val+1) % (2*n+3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let q (p : Equiv.Perm (Fin (2*n+3))) (i j : Fin (2*n+3)) :=
      (if s i = j then a (p i) else 0) + (if s j = i then a (p j) else 0)
    let legal (p : Equiv.Perm (Fin (2*n+3))) (J : Type) [Fintype J]
        (g : Fin (2*n+3) → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q p i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let L := 2*n+3 + ∑ i, a i
    let b (r : Fin (n+1)) :=
      a ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.succ_le_succ (Nat.le_trans
        (Nat.le_mul_of_pos_left n (Nat.succ_pos 1)) (Nat.le_add_right _ 2)))⟩ *
      a ⟨2*n+1-r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))⟩
    ∃ (d : Equiv.Perm (Fin (2*n+3)) → ℕ) (z : Equiv.Perm (Fin (2*n+3))) (r : Fin (n+1)),
      (∀ i, (z i).val = if i.val % 2 = 0 then 2*n+2 - i.val / 2 else i.val / 2) ∧
      (∀ k, b r ≤ b k) ∧
      d (Equiv.refl _) = L + a ⟨0, Nat.succ_pos _⟩ * a ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ ∧
      d z = L + b r ∧
      ∀ p, d (Equiv.refl _) ≤ d p ∧ d p ≤ d z ∧
        (∃ i, d p = L + a (p i) * a (p (s i))) ∧
        (∀ j, d p ≤ L + a (p j) * a (p (s j))) ∧
        (∃ (g : Fin (2*n+3) → Fin (2*n+3) → ℝ) (w : Fin (2*n+3) → ℕ),
          legal p _ g ∧ (∑ j, w j) = d p ∧ ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
        (∀ (J : Type) [Fintype J] (g : Fin (2*n+3) → J → ℝ), legal p J g →
          ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → d p ≤ ∑ j, w j) := by
  intro s q legal L b
  choose d hits le attains lower using exact_delay a pos
  let z : Equiv.Perm (V n) := Equiv.ofBijective zig zig_inj.bijective_of_finite
  obtain ⟨r, _, hr⟩ := exists_min_image univ b univ_nonempty
  have best (k : Fin (n+1)) : b r ≤ b k := hr k (mem_univ k)
  have floor (p : Equiv.Perm (V n)) : L + a ⟨0, by omega⟩ * a ⟨1, by omega⟩ ≤ d p := by
    obtain ⟨i, hi⟩ := hits p
    rw [hi]
    exact Nat.add_le_add_left (smallest a ha _ _ (p.injective.ne (step_ne i).symm)) _
  have cap (p : Equiv.Perm (V n)) : d p ≤ L + b r := by
    obtain ⟨i, hi⟩ := bottleneck a ha p r
    exact (le p i).trans (Nat.add_le_add_left hi _)
  have low : d (Equiv.refl _) = L + a ⟨0, by omega⟩ * a ⟨1, by omega⟩ := by
    apply Nat.le_antisymm _ (floor _)
    let i : V n := ⟨0, by omega⟩
    have h : RingOrder.step i = ⟨1, by omega⟩ := by
      apply Fin.ext
      rw [step_val, ite_eq_right (by dsimp only [i]; omega)]
    have bound := le (Equiv.refl _) i
    change d (Equiv.refl _) ≤ L + a i * a (RingOrder.step i) at bound
    rw [h] at bound
    exact bound
  have high : d z = L + b r := by
    apply Nat.le_antisymm (cap _)
    obtain ⟨i, hi⟩ := hits z
    rw [hi]
    obtain ⟨k, hk⟩ := zig_bound a ha i
    exact Nat.add_le_add_left ((best k).trans hk) _
  refine ⟨d, z, r, fun _ => rfl, best, low, high, ?_⟩
  intro p
  obtain ⟨g, w, hg, total, score⟩ := attains p
  exact ⟨low.symm ▸ floor p, high.symm ▸ cap p, hits p, le p,
    ⟨g, w, ⟨hg.cap, hg.single, hg.block⟩, total, score⟩,
    fun J _ g h w hw => lower p J g ⟨h.1, h.2.1, h.2.2⟩ w hw⟩

#print axioms odd_cycle_rearrangement

/-- Placement alone can change the strict delay by more than any given
factor, even on five vertices. The two placements in each instance have
the same weight multiset, with two copies of m and three copies of m². -/
theorem unbounded_pentagon_ratio (R : ℕ) :
    let s (i : Fin 5) : Fin 5 := ⟨(i.val+1) % 5, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let q (b : Fin 5 → ℕ) (i j : Fin 5) :=
      (if s i = j then b i else 0) + (if s j = i then b j else 0)
    let legal (b : Fin 5 → ℕ) (J : Type) [Fintype J] (g : Fin 5 → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q b i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let sharp (b : Fin 5 → ℕ) (d : ℕ) :=
      (∃ (g : Fin 5 → Fin 5 → ℝ) (w : Fin 5 → ℕ), legal b _ g ∧ (∑ j, w j) = d ∧
        ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
      (∀ (J : Type) [Fintype J] (g : Fin 5 → J → ℝ), legal b J g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → d ≤ ∑ j, w j)
    ∃ m : ℕ, 0 < m ∧
      sharp ![m,m,m^2,m^2,m^2] (5+2*m+4*m^2) ∧
      sharp ![m^2,m,m^2,m,m^2] (5+2*m+3*m^2+m^3) ∧
      R * (5+2*m+4*m^2) < 5+2*m+3*m^2+m^3 := by
  intro s q legal sharp
  let m := 11*R+1
  have pm : 0 < m := by unfold m; omega
  have hm : m ≤ m^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ pm
  let a : Fin 5 → ℕ := ![m,m,m^2,m^2,m^2]
  have ha : Monotone a := by
    intro i j le
    have val : ∀ k, a k = if k.val < 2 then m else m^2 := by
      intro k
      have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by revert k; decide
      rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
    rw [val i, val j]
    split_ifs <;> omega
  have pos (i : Fin 5) : 0 < a i := pm.trans_le (ha (Fin.zero_le i))
  obtain ⟨d, z, r, hz, _, low, high, facts⟩ := odd_cycle_rearrangement 1 a ha pos
  have L : (∑ i, a i) = m + (m + (m^2 + (m^2 + m^2))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  have sharpAt (p : Equiv.Perm (Fin 5)) : sharp (fun i => a (p i)) (d p) :=
    (facts p).2.2.2.2
  have perm : (fun i => a (z i)) = ![m^2,m,m^2,m,m^2] := by
    have e : (fun i => z i) = (![4,0,3,1,2] : Fin 5 → Fin 5) := by
      funext i
      apply Fin.ext
      rw [hz]
      revert i
      decide
    funext i
    change a ((fun j => z j) i) = _
    rw [e]
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  have d₀ : d (Equiv.refl _) = 5+2*m+4*m^2 := by
    rw [low, L]
    change 5 + (m + (m + (m^2 + (m^2 + m^2)))) + m * m = _
    ring
  have d₁ : d z = 5+2*m+3*m^2+m^3 := by
    rw [high, L]
    have h : r = 0 ∨ r = 1 := (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) r
    rcases h with rfl|rfl <;>
      change 5 + (m + (m + (m^2 + (m^2 + m^2)))) + m * m^2 = _ <;> ring
  refine ⟨m, pm, ?_, ?_, ?_⟩
  · rw [← d₀]
    exact sharpAt (Equiv.refl _)
  · rw [← d₁, ← perm]
    exact sharpAt z
  · have le : 5+2*m+4*m^2 ≤ 11*m^2 := by omega
    calc
      _ ≤ R * (11*m^2) := Nat.mul_le_mul_left _ le
      _ = (11*R) * m^2 := by ring
      _ < m * m^2 := Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (by omega)
      _ ≤ 5+2*m+3*m^2+m^3 := by rw [show m * m^2 = m^3 by ring]; omega

#print axioms unbounded_pentagon_ratio
end Graviterra.Delay

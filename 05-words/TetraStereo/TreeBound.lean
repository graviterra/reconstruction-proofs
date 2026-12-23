module

public import TetraStereo.Credit
public import TetraStereo.CreditExists
public import TetraStereo.Coupling
public import TetraStereo.Forest
public import TetraStereo.ThresholdLaw
public import TetraStereo.Threshold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Simultaneous weighted order bounds on forests

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A rank orders every sampled orientation. We unfold counts for a common
finite number of steps, large enough for the recursion to stabilize on
the positive mass samples. Unfolding on all samples also gives locality
on each side of an edge cut. The coupling identity then applies directly.
-/

noncomputable section
open Finset
namespace Graviterra.Delay
namespace Bounds
variable {I S : Type*} [Fintype I]
  (q : I → I → ℕ) (b : I → ℕ) (p : I → I → ℝ) (u : I → S → ℝ)

def count (a : I → S) : ℕ → I → ℕ
  | 0, _ => 0
  | n+1, i => b i + ∑ k, if u i (a i) < p k i then q k i * count a n k else 0

lemma side (symm : ∀ j l, q j l = q l j) (k i : I) (c : I → Bool) (ck : c k = true)
    (hd : ∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i)
    (a v : I → S) (stop : ¬u k (a k) < p i k) (n : ℕ) :
    count q b p u (fun j => if c j then a j else v j) n k = count q b p u a n k := by
  suffices h : ∀ j, c j = true →
      count q b p u (fun t => if c t then a t else v t) n j = count q b p u a n j from h k ck
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro j hj
    rw [count,count]
    simp only [hj,ite_true]
    congr 1
    apply sum_congr rfl
    intro l _
    by_cases h : 0 < q l j
    · cases v' : c l with
      | false =>
        obtain ⟨rfl,rfl⟩ := hd j l (by rwa [symm]) hj v'
        · simp [stop]
      | true => rw [ih l v']
    · simp [Nat.eq_zero_of_not_pos h]

lemma stable (a : I → S) (r : I → ℕ)
    (before : ∀ k i, 0 < q k i → u i (a i) < p k i → r k < r i) (n : ℕ) :
    ∀ i, r i < n → count q b p u a (n+1) i = count q b p u a n i := by
  induction n with
  | zero => exact fun i h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro i hi
    conv_rhs => rw [count]
    rw [count]
    congr 1
    apply sum_congr rfl
    intro k _
    by_cases h : q k i = 0
    · simp [h]
    split
    next z =>
      rw [ih k (lt_of_lt_of_le (before k i (Nat.pos_of_ne_zero h) z) (Nat.le_of_lt_succ hi))]
    next => rfl

end Bounds
open Bounds

private theorem of_credit {I : Type*} [Fintype I] [DecidableEq I]
    (q : I → I → ℕ) (b : I → ℕ) (F : I → Finset I → ℕ)
    (hb : ∀ i, 0 < b i) (base : ∀ i, b i ≤ F i ∅)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (forest : ∀ k i, 0 < q k i → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i)
    (p : I → I → ℝ) (A : I → I → ℕ)
    (hp : ∀ i j, 0 ≤ p i j) (opp : ∀ i j, p i j + p j i = 1)
    (ha : ∀ i j, 0 < A i j)
    (credit : ∀ i j, (F i ∅:ℝ) + (∑ k, if 1 - p i j < p k i
      then (q k i:ℝ) * (p k i * A k i) else 0) ≤ A i j)
    (total : ∀ i, (F i ∅:ℝ) + (∑ k, (q k i:ℝ) * (p k i * A k i)) ≤ F i univ)
    (growth : ∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j) :
    ∃ n : ℕ, ∃ P : (I → Fin n) → ℝ, ∃ r x : (I → Fin n) → I → ℕ,
      (∀ a, 0 ≤ P a) ∧ (∑ a, P a = 1) ∧ (∀ a, Function.Injective (r a)) ∧
      (∀ a, P a ≠ 0 → ∀ i, x a i =
        b i + ∑ k, if r a k < r a i then q k i * x a k else 0) ∧
      ∀ i, ∑ a, P a * x a i ≤ F i univ := by
  obtain ⟨n,m,u,nm,hm,hu,avg,overlap⟩ :=
    threshold_law p (fun k i => ⟨hp k i,by linarith [opp k i,hp i k]⟩)
  obtain ⟨P,np,mass,loc,tree⟩ :=
    tree_law q p m u symm diag forest hp opp (fun i s => (nm i s).le) hm hu avg
  let S := I → Fin n
  let R := fun (a : S) k i => 0 < q k i ∧ u i (a i) < p k i ∧ p i k ≤ u k (a k)
  have ord (a : S) := nested_order q A p (fun i => u i (a i)) (R a) ha opp growth
    (fun i => (hu _ _).1) (fun _ _ h => h)
  choose r inj step using ord
  have arrow (a : S) (pa : P a ≠ 0) (k i : I) (h : 0 < q k i) :
      u i (a i) < p k i ↔ r a k < r a i := by
    have he := (tree k i h).1 a pa
    constructor
    · intro hk
      exact step a k i ⟨h,hk,not_lt.mp (he.mp hk)⟩
    · intro hk
      by_contra bad
      exact hk.not_gt (step a i k ⟨by rwa [symm],of_not_not (mt he.mpr bad),not_lt.mp bad⟩)
  let N := (univ : Finset S).sup (fun a => univ.sup (r a)) + 1
  let x := fun (a : S) i => count q b p u a N i
  have recx (a : S) (pa : P a ≠ 0) (i : I) :
      x a i = b i + ∑ k, if u i (a i) < p k i then q k i * x a k else 0 := by
    have h : r a i < N := Nat.lt_succ_of_le (le_trans
      (le_sup (f := r a) (mem_univ i))
      (le_sup (f := fun a => univ.sup (r a)) (mem_univ a)))
    exact (stable q b p u a (r a) (fun k i e => (arrow a pa k i e).mp) N i h).symm
  have order_law (a : S) (pa : P a ≠ 0) (i : I) :
      x a i = b i + ∑ k, if r a k < r a i then q k i * x a k else 0 := by
    rw [recx a pa i]
    congr 1
    apply sum_congr rfl
    intro k _
    rcases (Nat.zero_le (q k i)).eq_or_lt with h|h
    · simp [← h]
    · simp only [arrow a pa k i h]
  let e := fun (a : S) i j => if u i (a i) < p j i then (0:ℝ) else 1
  let L := fun (a : S) k i => if u i (a i) < p k i then (1:ℝ) else 0
  have agree (a : S) (pa : P a ≠ 0) (k i : I) (h : 0 < q k i) : e a k i = L a k i := by
    unfold e L
    simp only [(tree k i h).1 a pa]
    by_cases hi : u k (a k) < p i k <;> simp [hi]
  have law (a : S) (i : I) (pa : P a ≠ 0) :
      (x a i:ℝ) = b i + ∑ k, (q k i:ℝ) * (e a k i * x a k) := by
    rw [recx a pa i,Nat.cast_add,Nat.cast_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    by_cases hk : q k i = 0
    · simp [hk]
    rw [agree a pa k i (Nat.pos_of_ne_zero hk)]
    unfold L
    split <;> simp
  have marg (i j : I) : ∑ a, P a * e a i j = p i j := by
    let f := fun s => if u i s < p j i then (0:ℝ) else 1
    refine (loc i f).trans ?_
    have cmp (s) : m i s * f s = m i s - m i s * (if u i s < p j i then 1 else 0) := by
      unfold f
      split <;> simp
    simp only [cmp,sum_sub_distrib,hm,avg]
    linarith [opp i j]
  have mixed (k i j : I) (hk : 0 < q k i) :
      (∑ a, P a * (e a i j * (e a k i * x a k))) =
        max 0 (p k i + p i j - 1) / p k i * ∑ a, P a * (e a k i * x a k) := by
    obtain ⟨c,ck,_,hd,splitLaw⟩ := (tree k i hk).2
    let f := fun s => if u i s < p j i then (0:ℝ) else 1
    have sl := splitLaw (fun a => (x a k : ℝ))
      (fun a v h => congrArg Nat.cast (side q b p u symm k i c ck hd a v h N)) f
    have ov : ∑ s, m i s * ((if u i s < p k i then 1 else 0) * f s) =
        max 0 (p k i + p i j - 1) := by
      rw [show p k i + p i j - 1 = p k i - p j i by linarith [opp i j]]
      simpa only [mul_assoc,f] using overlap k i j
    rw [ov] at sl
    have repl (g : S → ℝ) :
        (∑ a, P a * (g a * (e a k i * x a k))) = ∑ a, P a * (g a * (L a k i * x a k)) := by
      apply sum_congr rfl
      intro a _
      by_cases pa : P a = 0
      · simp [pa]
      rw [agree a pa k i hk]
    have rep := repl (fun _ => 1)
    simp only [one_mul] at rep
    rw [repl (fun a => e a i j),rep]
    exact sl
  have he (a : S) (i j : I) : 0 ≤ e a i j ∧ e a i j ≤ 1 := by
    unfold e
    split <;> simp
  refine ⟨n,P,r,x,np,mass,inj,order_law,?_⟩
  have bound := nested_costs q (fun i => b i) (fun i => F i univ) (fun i j => A i j)
    P e (fun a i => x a i) (fun i => Nat.cast_pos.mpr (hb i))
    (fun i j => Nat.cast_pos.mpr (ha i j)) np mass he (fun _ _ => Nat.cast_nonneg _) law
  dsimp only at bound
  simp only [marg] at bound
  exact (bound mixed (fun i j _ =>
    (add_le_add_left (Nat.cast_le.mpr (base i)) _).trans (credit i j))
    (fun i => (add_le_add_left (Nat.cast_le.mpr (base i)) _).trans (total i))).2


/-- Theorem 17, in a stronger combinatorial form. The prefix laws alone
imply the simultaneous order bounds for any finite forest. Each edge
is a bridge, witnessed by its cut. The count recursion is asserted at
every positive-mass order. -/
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
  have positive (i : I) (U : Finset I) : 0 < F i U :=
    (hb i).trans_le ((base i).trans (mono i (empty_subset _)))
  obtain ⟨p,hp,opp,credit,total,growth⟩ :=
    exists_credit q F positive mono symm diag floors
  exact of_credit q b F hb base symm diag forest p
    (fun i j => F i (univ.filter fun k => 1 - p i j < p k i))
    hp opp (fun i _ => positive i _) credit total growth

#print axioms forest_budget


private theorem priced {I Z : Type*} [Fintype I] [Fintype Z]
    (P : Z → ℝ) (x : Z → I → ℕ) (N c : I → ℕ)
    (np : ∀ z, 0 ≤ P z) (mass : ∑ z, P z = 1)
    (bound : ∀ i, ∑ z, P z * x z i ≤ N i) :
    ∃ z, P z ≠ 0 ∧ (∑ i, c i * x z i) ≤ ∑ i, c i * N i := by
  have price : (∑ z, P z * (∑ i, c i * x z i : ℕ)) ≤
      ∑ z, P z * (∑ i, c i * N i : ℕ) := by
    rw [←sum_mul,mass,one_mul]
    simp only [Nat.cast_sum,Nat.cast_mul,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    simpa only [mul_sum,mul_left_comm] using
      mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg (α := ℝ) (c i))
  by_contra! neg
  have ex : ∃ z, P z ≠ 0 := by
    by_contra! zero
    simp [zero] at mass
  obtain ⟨z,hz⟩ := ex
  refine price.not_gt (sum_lt_sum ?_ ⟨z,mem_univ _,mul_lt_mul_of_pos_left
    (Nat.cast_lt.mpr (neg z hz)) (lt_of_le_of_ne (np z) (Ne.symm hz))⟩)
  intro a _
  by_cases ha : P a = 0
  · simp [ha]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (neg a ha).le) (np a)

/-- The simultaneous forest bound for every winning expanded word.
The order distribution is independent of prices. Its expected count
at vertex i is bounded by the exact minimum prefix after losses from
the neighbors of i, even if other rows cause additional losses. -/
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
  intro V B D
  obtain ⟨F,minimal,low,mono,_,_,bound,floors⟩ := threshold_prefix q r g cap single block hw
  let G := fun i U => F i (U ∩ B i)
  have mg (i) : Monotone (G i) := fun _ _ h => mono i (inter_subset_inter h (Subset.refl _))
  have fg (i j) (ne : i ≠ j) (U T : Finset I) (hu : j ∉ U) (ht : i ∉ T) :
      q i j ≤ (G i (insert j U) - G i U) / G j T + (G j (insert i T) - G j T) / G i U := by
    by_cases z : q i j = 0
    · rw [z]
      exact Nat.zero_le _
    have ij : j ∈ B i := mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero z⟩
    have ji : i ∈ B j := mem_filter.mpr ⟨mem_univ _,by rw [symm]; exact Nat.pos_of_ne_zero z⟩
    unfold G
    rw [insert_inter_of_mem ij,insert_inter_of_mem ji]
    exact floors i j ne _ _ (fun h => hu (mem_inter.mp h).1) (fun h => ht (mem_inter.mp h).1)
  obtain ⟨n,P,f,x,np,mass,inj,law,cost⟩ := forest_budget q (fun i => 1 + r i) G
    (fun _ => Nat.add_pos_left (by decide) _) (fun i => low i _) symm diag forest mg fg
  simp only [G,univ_inter] at cost
  have room (i) := (mono i (subset_univ (B i))).trans (bound i)
  refine ⟨fun i => F i (B i),n,P,f,x,?_,np,mass,inj,law,fun i => ⟨cost i,room i⟩,?_⟩
  · intro i
    have di : D i = (r i : ℝ) + ∑ k ∈ B i, if i = k then 0 else -(∑ w ∈ V k, g i w) := by
      unfold D
      congr 1
      apply sum_congr rfl
      intro k hk
      have ne : i ≠ k := fun h => by
        have a : 0 < q i k := (mem_filter.mp hk).2
        rw [←h,diag] at a
        exact (lt_irrefl _ a)
      simp [ne]
    rw [di]
    exact minimal i (B i)
  · intro c
    exact priced P x (fun i => (V i).card) c np mass
      (fun i => (cost i).trans (Nat.cast_le.mpr (room i)))

#print axioms forest_win

end Graviterra.Delay

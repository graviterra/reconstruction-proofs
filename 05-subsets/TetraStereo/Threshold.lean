module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Prefix increments with arbitrary thresholds

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

This extends the strict-positive prefix law to every nonnegative
integer threshold. Each column is a position of the expanded word.
The short-set hypothesis suffices, so no repetition is needed within
the prohibition test. The minimizing subsets define the exact prefixes
even if some gains tie. The two-row selection and capping arguments
adapt DelayRace and DelayPrefixCap from the 4.28.0 archive.
-/

noncomputable section
namespace Graviterra.Delay
open Finset



namespace DelayRace
variable {ι : Type*} [DecidableEq ι]
variable {I J S : Finset ι} {x y : ι → ℝ} {A B m n : ℕ}

private def Fits (I J : Finset ι) (x y : ι → ℝ) (m n : ℕ) (S : Finset ι) : Prop :=
  S ⊆ I ∪ J ∧ (I ∩ S).card ≤ m ∧ (J ∩ S).card ≤ n ∧
    (∑ i ∈ S, x i) ≤ 1 ∧ (∑ i ∈ S, y i) ≤ 1

private theorem Fits.swap (h : Fits I J x y m n S) : Fits J I y x n m S :=
  ⟨by rw [union_comm]; exact h.1, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩

private theorem largest (I J : Finset ι) (x y : ι → ℝ) (m n : ℕ) :
    ∃ S, Fits I J x y m n S ∧ ∀ T, Fits I J x y m n T → T.card ≤ S.card := by
  classical
  let F := (I ∪ J).powerset.filter (Fits I J x y m n)
  have h : F.Nonempty := ⟨∅, by simp [F, Fits]⟩
  obtain ⟨S,hS,maxS⟩ := exists_max_image F card h
  exact ⟨S,(mem_filter.mp hS).2,fun T hT =>
    maxS T (mem_filter.mpr ⟨mem_powerset.mpr hT.1,hT⟩)⟩

private theorem leftover (hd : Disjoint I J) (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0)
    (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0) (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i)
    (hs : S ⊆ I ∪ J) (hz : (∑ i ∈ S, x i) ≤ 0) : A ≤ (I \ S).card := by
  have eq := sum_sdiff (f := x) hs
  rw [union_sdiff_distrib, sum_union (hd.mono sdiff_subset sdiff_subset)] at eq
  have lo : (∑ i ∈ J \ S, x i) ≤ 0 :=
    sum_nonpos fun i hi => (hj i (mem_sdiff.mp hi).1).2
  have up : (∑ i ∈ I \ S, x i) ≤ ((I \ S).card:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ I \ S, (1:ℝ) := sum_le_sum fun i h => (hi i (mem_sdiff.mp h).1).1
      _ = _ := by simp
  have lt : (A:ℝ) < ((I \ S).card:ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

private theorem saturated (hA : 0 < A) (hB : 0 < B) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hI : I.card < A + m*B)
    (hs : Fits I J x y m n S) (maxS : ∀ T, Fits I J x y m n T → T.card ≤ S.card)
    (hz : (∑ i ∈ S, x i) ≤ 0) :
    0 < B-1 ∧ (I \ S).card < A + m*(B-1) ∧ (I ∩ S).card = m := by
  obtain ⟨sub,ci,cj,_,sy⟩ := hs
  have low := leftover hd hi hj hx sub hz
  have full : (I ∩ S).card = m := by
    by_contra ne
    obtain ⟨i,hi'⟩ := card_pos.mp (hA.trans_le low)
    obtain ⟨hI',hS'⟩ := mem_sdiff.mp hi'
    have hJ' := disjoint_left.mp hd hI'
    obtain ⟨cap,neg⟩ := hi i hI'
    have add : Fits I J x y m n (insert i S) := by
      refine ⟨insert_subset (mem_union_left _ hI') sub, ?_, ?_, ?_, ?_⟩
      · rw [inter_insert_of_mem hI', card_insert_of_notMem (by simp [hS'])]
        omega
      · rwa [inter_insert_of_notMem hJ']
      · rw [sum_insert hS']
        exact (add_le_of_nonpos_right hz).trans cap
      · rw [sum_insert hS']
        exact (add_le_of_nonpos_left neg).trans sy
    have bad := maxS _ add
    rw [card_insert_of_notMem hS'] at bad
    omega
  have size := card_sdiff_add_card_inter I S
  have mul : m*B = m*(B-1) + m := by
    rw [← Nat.mul_succ, show (B-1).succ = B by omega]
  have shrink : (I \ S).card < A + m*(B-1) := by omega
  refine ⟨?_,shrink,full⟩
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e, mul_zero, add_zero] at shrink
  exact shrink.not_ge low

private theorem used (hs : S ⊆ I ∪ J) (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0)
    (hn : 0 < n) (sat : (∑ i ∈ S, y i) ≤ 0 → (J ∩ S).card = n) :
    (J \ S).card < J.card := by
  have size := card_sdiff_add_card_inter J S
  by_contra! e
  have z : (J ∩ S).card = 0 := by omega
  have low : (∑ i ∈ S, y i) ≤ 0 := by
    apply sum_nonpos
    intro i h
    rcases mem_union.mp (hs h) with h'|h'
    · exact (hi i h').2
    · exact ((card_pos.mpr ⟨i,mem_inter.mpr ⟨h',h⟩⟩).ne' z).elim
  exact hn.ne (z.symm.trans (sat low))

private theorem descent (fuel : ℕ) (h : A+B ≤ fuel) (hA : 0 < A) (hB : 0 < B)
    (hm : 0 < m) (hn : 0 < n) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hy : (B:ℝ)-1 < ∑ i ∈ I ∪ J, y i)
    (hI : I.card < A + m*B) (hJ : J.card < B + n*A)
    (block : ∀ S ⊆ I ∪ J, S.card ≤ m+n → (∑ i ∈ S, x i) ≤ 0 ∨ (∑ i ∈ S, y i) ≤ 0) :
    False := by
  induction fuel generalizing I J A B with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨S,hs,maxS⟩ := largest I J x y m n
    have satX := saturated hA hB hd hi hj hx hI hs maxS
    have satY := saturated hB hA hd.symm hj hi (by rwa [union_comm]) hJ hs.swap
      (fun T h => maxS T h.swap)
    obtain ⟨sub,ci,cj,sx,sy⟩ := hs
    have size : S.card ≤ m+n := by
      have eq : S = (I ∩ S) ∪ (J ∩ S) := by
        ext i
        simp only [mem_union,mem_inter]
        exact ⟨fun h => (mem_union.mp (sub h)).imp (fun a => ⟨a,h⟩) (fun a => ⟨a,h⟩),
          fun h => h.elim And.right And.right⟩
      exact (congrArg card eq).le.trans ((card_union_le _ _).trans (Nat.add_le_add ci cj))
    have eqX := sum_sdiff (f := x) sub
    have eqY := sum_sdiff (f := y) sub
    rw [union_sdiff_distrib] at eqX eqY
    have hd' : Disjoint (I \ S) (J \ S) := hd.mono sdiff_subset sdiff_subset
    have hi' : ∀ i ∈ I \ S, x i ≤ 1 ∧ y i ≤ 0 := fun i h => hi i (mem_sdiff.mp h).1
    have hj' : ∀ j ∈ J \ S, y j ≤ 1 ∧ x j ≤ 0 := fun j h => hj j (mem_sdiff.mp h).1
    have block' (T : Finset ι) (ht : T ⊆ (I \ S) ∪ (J \ S)) :=
      block T (ht.trans (union_subset_union sdiff_subset sdiff_subset))
    rcases block S sub size with hz|hz
    · obtain ⟨pos,shrink,_⟩ := satX hz
      have other := used sub hi hn (fun e => (satY e).2.2)
      refine ih (A := A) (B := B-1) (by omega) hA pos hd' hi' hj' ?_ ?_ shrink
        (by omega) block'
      · linarith
      · rw [Nat.cast_sub hB, Nat.cast_one]
        linarith
    · obtain ⟨pos,shrink,_⟩ := satY hz
      have other := used (I := J) (J := I) (S := S) (by rwa [union_comm]) hj hm
        (fun e => (satX e).2.2)
      refine ih (A := A-1) (B := B) (by omega) pos hB hd' hi' hj' ?_ ?_ (by omega)
        shrink block'
      · rw [Nat.cast_sub hA, Nat.cast_one]
        linarith
      · linarith

end DelayRace

/-- An integer obstruction for two disjoint sets of positions. The two
quotients use opposite thresholds and are rounded down separately. -/
theorem delay_race {ι : Type*} [DecidableEq ι] (I J : Finset ι) (x y : ι → ℝ)
    (A B q : ℕ) (hA : 0 < A) (hB : 0 < B) (hd : Disjoint I J)
    (hi : ∀ i ∈ I, x i ≤ 1 ∧ y i ≤ 0) (hj : ∀ j ∈ J, y j ≤ 1 ∧ x j ≤ 0)
    (hx : (A:ℝ)-1 < ∑ i ∈ I ∪ J, x i) (hy : (B:ℝ)-1 < ∑ i ∈ I ∪ J, y i)
    (block : ∀ S ⊆ I ∪ J, S.card ≤ q+1 → (∑ i ∈ S, x i) ≤ 0 ∨ (∑ i ∈ S, y i) ≤ 0) :
    q ≤ (I.card-A)/B + (J.card-B)/A := by
  by_contra! bad
  let m := (I.card-A)/B + 1
  let n := (J.card-B)/A + 1
  have hI : I.card-A < m*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  have hJ : J.card-B < n*A := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
  exact DelayRace.descent (A+B) le_rfl hA hB (m := m) (n := n)
    (Nat.succ_pos _) (Nat.succ_pos _) hd hi hj hx hy (by omega) (by omega)
    (fun S hs h => block S hs (by unfold m n at h; omega))



theorem prefix_cap {J : Type*} [DecidableEq J] (g : J → ℝ)
    (W : Finset J) (k : ℕ) (D : ℝ) (hk : 0 < k)
    (large : D < ∑ j ∈ W, g j)
    (small : ∀ V ⊆ W, V.card < k → ∑ j ∈ V, g j ≤ D) :
    ∃ c : ℝ, 0 < c ∧ (∃ j ∈ W, g j = c) ∧
      (k:ℝ)-1 < ∑ j ∈ W, min 1 (g j / c) := by
  induction k generalizing W D with
  | zero => omega
  | succ k ih =>
    have hD : 0 ≤ D := by simpa using small ∅ (empty_subset _) (by simp)
    have hw : W.Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty.mp e, sum_empty] at large
      exact hD.not_gt large
    obtain ⟨j,hj,mj⟩ := exists_max_image W g hw
    have hp : 0 < g j := by
      by_contra! h
      exact (hD.trans_lt large).not_ge (sum_nonpos fun v hv => (mj v hv).trans h)
    by_cases z : k = 0
    · subst k
      refine ⟨g j,hp,⟨j,hj,rfl⟩,?_⟩
      have eq : (∑ v ∈ W, min 1 (g v / g j)) = (∑ v ∈ W, g v) / g j := by
        simp only [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro v hv
        rw [← div_eq_mul_inv]
        exact min_eq_right ((div_le_one hp).mpr (mj v hv))
      rw [eq]
      simpa using div_pos (hD.trans_lt large) hp
    have l : D - g j < ∑ v ∈ W.erase j, g v := by
      rw [← add_sum_erase _ g hj] at large
      linarith
    have s (V : Finset J) (sub : V ⊆ W.erase j) (card : V.card < k) :
        ∑ v ∈ V, g v ≤ D - g j := by
      have out : j ∉ V := fun h => notMem_erase _ _ (sub h)
      have b := small (insert j V) (insert_subset hj (sub.trans (erase_subset _ _)))
        (by rw [card_insert_of_notMem out]; omega)
      rw [sum_insert out] at b
      linarith
    obtain ⟨c,hc,⟨v,hv,ev⟩,bc⟩ := ih _ _ (Nat.pos_of_ne_zero z) l s
    have hv' := (mem_erase.mp hv).2
    refine ⟨c,hc,⟨v,hv',ev⟩,?_⟩
    have hle : c ≤ g j := ev ▸ mj v hv'
    rw [← add_sum_erase _ _ hj,min_eq_left ((one_le_div hc).mpr hle)]
    push_cast
    linarith

private theorem prefix_nonpos {J : Type*} (g : J → ℝ) (c : ℝ) (hc : 0 < c)
    (V : Finset J) (h : (∑ w ∈ V, g w) ≤ 0) :
    (∑ w ∈ V, min 1 (g w / c)) ≤ 0 := by
  calc
    _ ≤ ∑ w ∈ V, g w / c := sum_le_sum fun _ _ => min_le_right _ _
    _ = (∑ w ∈ V, g w) / c := by simp only [div_eq_mul_inv,sum_mul]
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hc.le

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
  intro P loss D
  classical
  have hp {i w} : w ∈ P i ↔ 0 < g i w := by simp [P]
  have partition : ∑ i, (P i).card ≤ Fintype.card J := by
    simp only [card_eq_sum_ones, P, sum_filter]
    rw [sum_comm, ← card_univ, card_eq_sum_ones]
    apply sum_le_sum
    intro w _
    by_cases h : ∃ i, 0 < g i w
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i, ite_eq_left hi]
      · intro k _ hk
        exact ite_eq_right fun h => hk (single _ _ _ h hi)
      · simp
    · push Not at h
      simp [not_lt.mpr (h _)]
  have neg {i k : I} (e : i ≠ k) {w : J} (h : w ∈ P k) : g i w ≤ 0 :=
    le_of_not_gt fun u => e (single _ _ _ u (hp.mp h))
  have nn (i k) : 0 ≤ loss i k := by
    unfold loss
    split
    · exact le_rfl
    · rename_i e
      exact neg_nonneg.mpr (sum_nonpos fun _ hw => neg e hw)
  have more (i) : (r i : ℝ) + (∑ k, loss i k) < ∑ w ∈ P i, g i w := by
    have h : (∑ w, g i w) ≤ ∑ k, ∑ w ∈ P k, g i w := by
      simp only [P,sum_filter]
      rw [sum_comm (s := (univ : Finset I))]
      apply sum_le_sum
      intro w _
      by_cases h : ∃ k, 0 < g k w
      · obtain ⟨k,hk⟩ := h
        rw [sum_eq_single k, ite_eq_left hk]
        · intro j _ hj
          exact ite_eq_right fun t => hj (single _ _ _ t hk)
        · simp
      · push Not at h
        simpa [not_lt.mpr (h _)] using h i
    rw [← add_sum_erase univ (fun k => loss i k) (mem_univ i)]
    rw [← add_sum_erase univ (fun k => ∑ w ∈ P k, g i w) (mem_univ i)] at h
    have z : ∑ k ∈ univ.erase i, loss i k = -(∑ k ∈ univ.erase i, ∑ w ∈ P k, g i w) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1.symm
    rw [z,show loss i i = 0 by simp [loss]]
    linarith [hw i]
  have mono (i) : Monotone (D i) :=
    fun _ _ h => add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg h fun k _ _ => nn i k)
  have pick (i : I) (S : Finset I) : ∃ u : Finset J, u ⊆ P i ∧ D i S < ∑ w ∈ u, g i w ∧
      ∀ v ⊆ P i, v.card < u.card → ∑ w ∈ v, g i w ≤ D i S := by
    let s := (P i).powerset.filter fun v => D i S < ∑ w ∈ v, g i w
    have h : P i ∈ s := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
      (mono i (subset_univ S)).trans_lt (more i)⟩
    obtain ⟨u,hu,mi⟩ := exists_min_image s Finset.card ⟨_,h⟩
    refine ⟨u,mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2,?_⟩
    intro v hv lt
    exact le_of_not_gt fun z => lt.not_ge (mi v (mem_filter.mpr ⟨mem_powerset.mpr hv,z⟩))
  choose U sub large small using pick
  have low (i S) : 1 + r i ≤ (U i S).card := by
    have up : (∑ w ∈ U i S, g i w) ≤ ((U i S).card : ℝ) := by
      simpa using (sum_le_sum (s := U i S) (fun w _ => cap i w))
    have more' : (r i : ℝ) < ((U i S).card : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_add_of_nonneg_right
        (sum_nonneg fun k _ => nn i k)) (large i S)) up
    have : r i < (U i S).card := by exact_mod_cast more'
    omega
  have pos (i S) : 0 < (U i S).card := by have := low i S; omega
  refine ⟨fun i S => (U i S).card, ?_, low, ?_, ?_, partition,fun i => card_le_card (sub i univ),?_⟩
  · exact fun i S => ⟨⟨U i S, sub i S, rfl, large i S⟩, small i S⟩
  · intro i S T h
    exact le_of_not_gt fun lt => ((mono i h).trans_lt (large i T)).not_ge
      (small i S _ (sub i T) lt)
  · exact (sum_le_sum fun i _ => card_le_card (sub i univ)).trans partition
  have any_small (i S) (V : Finset J) (lt : V.card < (U i S).card) : ∑ w ∈ V, g i w ≤ D i S := by
    let R := V.filter fun w => 0 < g i w
    have h : R ⊆ P i := fun w hv => hp.mpr (mem_filter.mp hv).2
    refine le_trans ?_ (small i S R h ((card_filter_le _ _).trans_lt lt))
    unfold R
    rw [sum_filter]
    apply sum_le_sum
    intro w _
    split
    · exact le_rfl
    · exact le_of_not_gt (by assumption)
  have disj {i k : I} (e : i ≠ k) (S T) : Disjoint (U i S) (U k T) :=
    disjoint_left.mpr fun w h1 h2 =>
      e (single _ _ w (hp.mp (sub i S h1)) (hp.mp (sub k T h2)))
  have wins {i k : I} (e : i ≠ k) (S T : Finset I) (out : k ∉ S) :
      D i S < ∑ w ∈ U i (insert k S) ∪ U k T, g i w := by
    rw [sum_union (disj e _ _)]
    have n : ∑ w ∈ P k \ U k T, g i w ≤ 0 :=
      sum_nonpos fun _ hw => neg e (mem_sdiff.mp hw).1
    have eq := sum_sdiff (f := g i) (sub k T)
    have a := large i (insert k S)
    unfold D at a ⊢
    rw [sum_insert out,show loss i k = -(∑ w ∈ P k, g i w) from ite_eq_right e] at a
    linarith
  intro i k e S T hs ht
  let X := U i (insert k S)
  let Y := U k (insert i T)
  obtain ⟨c,hc,_,bc⟩ := prefix_cap (g i) (X ∪ Y) _ _ (pos i S)
    (wins e S (insert i T) hs) (fun V _ => any_small i S V)
  obtain ⟨d,hd,_,bd⟩ := prefix_cap (g k) (X ∪ Y) _ _ (pos k T)
    (by rw [union_comm]; exact wins e.symm T (insert k S) ht) (fun V _ => any_small k T V)
  refine delay_race X Y (fun w => min 1 (g i w / c)) (fun w => min 1 (g k w / d))
    _ _ _ (pos i S) (pos k T) (disj e _ _) ?_ ?_ bc bd ?_
  · exact fun _ h => ⟨min_le_left _ _,(min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (neg e.symm (sub _ _ h)) hd.le)⟩
  · exact fun _ h => ⟨min_le_left _ _,(min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (neg e (sub _ _ h)) hc.le)⟩
  · intro V _ h
    exact (block i k e V h).imp
      (prefix_nonpos _ _ hc V) (prefix_nonpos _ _ hd V)

#print axioms threshold_prefix

/-- The input word is restricted to the receiving block. A threshold D
may include arbitrary external losses. Trimming each row to its shortest
sufficient prefix and clipping gives an actual word beating the new
threshold h-1. The output table preserves all pair prohibitions, even
for words with repeated positions. -/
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
  intro W
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint U := by
    intro i _ k _ ne
    exact disjoint_left.mpr fun j ji jk => ne (single i k j (hits i j ji) (hits k j jk))
  have good (i) : D i < ∑ j ∈ W, g i j := by
    unfold W
    rw [sum_biUnion dis,← add_sum_erase _ _ (mem_univ i)]
    have lhs := large i
    rw [sum_neg_distrib] at lhs
    linarith
  choose c hc _ above using fun i =>
    prefix_cap (g i) W (h i) (D i) (pos i) (good i) (fun V _ => small i V)
  let z (i : I) (j : J) := min 1 (g i j / c i)
  have sign (i j) : 0 < z i j ↔ 0 < g i j := by
    simp only [z,lt_min_iff,zero_lt_one,true_and]
    rw [lt_div_iff₀ (hc i),zero_mul]
  have keep (i : I) (w : J → ℕ) (bad : (∑ j, g i j * (w j:ℝ)) ≤ 0) :
      (∑ j, z i j * (w j:ℝ)) ≤ 0 := by
    apply le_trans _ (div_nonpos_of_nonpos_of_nonneg bad (hc i).le)
    rw [div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro j _
    rw [← div_eq_mul_inv,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  refine ⟨c,hc,fun _ _ => min_le_left _ _,?_,?_,?_,above⟩
  · exact fun i k j p r => single i k j ((sign i j).mp p) ((sign k j).mp r)
  · exact fun i k ne w len => (block i k ne w len).imp (keep i w) (keep k w)
  intro i
  ext j
  change j ∈ W.filter (fun j => 0 < z i j) ↔ j ∈ U i
  rw [mem_filter,sign]
  constructor
  · rintro ⟨jW,a⟩
    obtain ⟨k,_,b⟩ := mem_biUnion.mp jW
    exact (single i k j a (hits k j b)).symm ▸ b
  exact fun e => ⟨mem_biUnion.mpr ⟨i,mem_univ _,e⟩,hits i j e⟩

#print axioms cut_clip
end Graviterra.Delay
end

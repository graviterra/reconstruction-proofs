module
public import TetraStereo.Uniform
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-!
# Graviterra · Finite natural scores and permanent domination
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Scores
open Finset Replication.FiniteBudget Graviterra.Uniform
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

/-- Total score of an integer count word under a natural row. -/
def score (v x : D → ℕ) := ∑ j, x j * v j

lemma floor_gap (L : ℝ) (g : D → ℝ) (w : D → ℕ) :
    let y := fun j => ((⌊L*g j⌋ - 1 : ℤ) : ℝ)
    L * total g w - 2 * cost w ≤ total y w ∧
    total y w ≤ L * total g w - cost w := by
  intro y
  unfold total cost
  push_cast
  rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  constructor
  · refine sum_le_sum fun j _ => ?_
    have le : L*g j - 2 ≤ y j := by
      unfold y
      push_cast
      linarith [Int.lt_floor_add_one (L*g j)]
    exact (show L * ((w j:ℝ)*g j) - 2*w j = w j*(L*g j - 2) by ring).trans_le
      (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))
  refine sum_le_sum fun j _ => ?_
  have le : y j ≤ L*g j - 1 := by
    unfold y
    push_cast
    linarith [Int.floor_le (L*g j)]
  exact (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans_eq (by ring)

lemma translate (h : I → D → ℤ) :
    ∃ (r : D → ℕ) (s : I → D → ℕ), ∀ i w,
      total (fun j => (h i j : ℝ)) w = (score r w : ℝ) - score (s i) w := by
  let r := fun j => ∑ i, (h i j).toNat
  let s := fun i j => ((r j : ℤ) - h i j).toNat
  have rel (i) (j) : (h i j : ℝ) = r j - (s i j : ℝ) := by
    have ub : (h i j).toNat ≤ r j := single_le_sum
      (f := fun k => (h k j).toNat) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have e : h i j = (r j:ℤ) - s i j := by unfold s; omega
    exact_mod_cast e
  refine ⟨r,s,?_⟩
  intro i w
  simp only [total,score,Nat.cast_sum,Nat.cast_mul,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [rel,mul_sub]

/-- Simultaneously preserve all strict root wins and turn every tie
against the root into a strict loss on the entire finite grid. -/
theorem natural (g : I → D → ℝ) (N : ℕ) :
    ∃ (r : D → ℕ) (s : I → D → ℕ), ∀ i, ∀ w : Word D N,
      (0 < total (g i) w.val → score (s i) w.val < score r w.val) ∧
      (total (g i) w.val ≤ 0 → score r w.val < score (s i) w.val) := by
  let ratio := fun p : I × Word D N => 2 * (cost p.2.val:ℝ) / total (g p.1) p.2.val
  obtain ⟨R,hR⟩ := (Set.finite_range ratio).bddAbove
  let L := |R| + 1
  have pos : 0 < L := by unfold L; positivity
  let h := fun i j => ⌊L*g i j⌋ - 1
  obtain ⟨r,s,e⟩ := translate h
  refine ⟨r,s,?_⟩
  intro i w
  obtain ⟨lo,hi⟩ := floor_gap L (g i) w.val
  change L * total (g i) w.val - 2 * cost w.val ≤ total (fun j => (h i j:ℝ)) w.val at lo
  change total (fun j => (h i j:ℝ)) w.val ≤ L * total (g i) w.val - cost w.val at hi
  rw [e] at lo hi
  constructor
  · intro win
    have le : ratio (i,w) ≤ R := hR (Set.mem_range_self (i,w))
    have gt : ratio (i,w) < L := le.trans_lt (by unfold L; linarith [le_abs_self R])
    have big := (div_lt_iff₀ win).mp gt
    exact Nat.cast_lt.mp (show (score (s i) w.val:ℝ) < score r w.val by linarith)
  intro lose
  have le := mul_nonpos_of_nonneg_of_nonpos pos.le lose
  exact Nat.cast_lt.mp (show (score r w.val:ℝ) < score (s i) w.val by linarith [pos_cost w])

theorem realize (g : I → D → ℝ) (premise : Premise N g) :
    ∃ (r : D → ℕ) (s : I → D → ℕ),
      (∀ w : Word D N, ∃ i, score r w.val < score (s i) w.val) ∧
      (∀ i, ∃ w : Word D N, score r w.val < score (s i) w.val ∧
        ∀ j, j ≠ i → score (s j) w.val < score r w.val) ∧
      (∀ q : D → ℕ, cost q = N+1 → (∀ i, 0 < total (g i) q) →
        ∀ i, score (s i) q < score r q) := by
  obtain ⟨r,s,h⟩ := natural g (N+1)
  let up := fun x : Word D N =>
    (⟨x.val,x.property.1,x.property.2.trans (Nat.le_succ _)⟩ : Word D (N+1))
  refine ⟨r,s,?_,?_,?_⟩
  · intro x
    obtain ⟨i,fail⟩ := premise.1 x
    exact ⟨i,(h i (up x)).2 fail⟩
  · intro i
    obtain ⟨x,win⟩ := premise.2 i
    obtain ⟨k,fail⟩ := premise.1 x
    have e : k = i := Classical.byContradiction fun ne => fail.not_gt (win k ne)
    subst k
    exact ⟨x,(h i (up x)).2 fail,fun j ne => (h j (up x)).1 (win j ne)⟩
  intro q hq strict i
  exact (h i ⟨q,by omega,by omega⟩).1 (strict i)

lemma approx (g : I → D → ℝ) (p : D → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h : ∀ i, 0 < ∑ j, p j * g i j) :
    ∃ w : D → ℕ, ∀ i, 0 < total (g i) w := by
  let ratio := fun i => (∑ j, |g i j|) / (∑ j, p j * g i j)
  obtain ⟨R,hR⟩ := (Set.finite_range ratio).bddAbove
  let L := |R| + 1
  have pos : 0 < L := by unfold L; positivity
  let w := fun j => ⌊L * p j⌋₊
  refine ⟨w,?_⟩
  intro i
  have le : ratio i ≤ R := hR (Set.mem_range_self i)
  have gt : ratio i < L := le.trans_lt (by unfold L; linarith [le_abs_self R])
  have big := (div_lt_iff₀ (h i)).mp gt
  have e : L * (∑ j, p j * g i j) - ∑ j, |g i j| ≤ total (g i) w := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have l : (w j:ℝ) ≤ L*p j := Nat.floor_le (mul_nonneg pos.le (hp j))
    have u : L*p j < (w j:ℝ)+1 := Nat.lt_floor_add_one _
    rcases le_total 0 (g i j) with ng|ng
    · rw [abs_of_nonneg ng]
      linarith [mul_le_mul_of_nonneg_right u.le ng]
    rw [abs_of_nonpos ng]
    linarith [mul_le_mul_of_nonpos_right l ng]
  exact (sub_pos.mpr big).trans_le e

lemma basis (f : (D → ℝ) →ₗ[ℝ] ℝ) (v : D → ℝ) :
    ∑ j, f (Pi.single j 1) * v j = f v := by
  have e : (∑ i, v i • (Pi.single i 1 : D → ℝ)) = v := by
    funext j
    simp [Pi.single_apply]
  conv_rhs => rw [← e,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem permanent (g : I → D → ℝ) [Nonempty I] :
    (∀ w : D → ℕ, 0 < cost w → ∃ i, total (g i) w ≤ 0) ↔
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      ∀ j, ∑ i, t i * g i j ≤ 0 := by
  constructor
  · intro blocked
    let S : Set (I → ℝ) := {t | (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1}
    have compact : IsCompact S := by
      have hh : S = (⋂ i : I, {t | 0 ≤ t i}) ∩ {t | ∑ i, t i = (1:ℝ)} := by
        ext t; simp [S]
      apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0:I → ℝ)) (b := 1))
      · rw [hh]
        exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
          (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
      intro t ht
      exact ⟨ht.1,fun i => (single_le_sum (f := t) (fun j _ => ht.1 j) (mem_univ i)).trans_eq ht.2⟩
    have cv : Convex ℝ S := by
      intro y hy z hz a b ha hb h
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hb (hz.1 i)),?_⟩
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
        hy.2,hz.2,mul_one,h]
    let L : (I → ℝ) →ₗ[ℝ] (D → ℝ) :=
      { toFun := fun t => ∑ i, t i • g i
        map_add' := fun s t => by simp [add_smul,sum_add_distrib]
        map_smul' := fun a t => by simp [smul_sum,mul_smul] }
    let C := Set.Iic (0 : D → ℝ)
    have cn : Convex ℝ C := convex_Iic _
    by_contra bad
    have dis : Disjoint C (L '' S) := by
      rw [Set.disjoint_left]
      rintro y hy ⟨t,ht,rfl⟩
      apply bad
      refine ⟨t,ht.1,ht.2,fun j => ?_⟩
      simpa [L] using (show L t j ≤ (0:D → ℝ) j from hy j)
    obtain ⟨f,a,b,up,lt,low⟩ := geometric_hahn_banach_closed_compact
      cn isClosed_Iic (cv.linear_image L) (compact.image L.continuous_of_finiteDimensional) dis
    have pa : 0 < a := by simpa using up 0 (Set.mem_Iic.mpr le_rfl)
    let p := fun j => f (Pi.single j 1)
    have nn (j) : 0 ≤ p j := by
      by_contra! neg
      have negmul : a / p j ≤ 0 := (div_neg_of_pos_of_neg pa neg).le
      have mem : (a / p j) • (Pi.single j 1 : D → ℝ) ∈ C := by
        intro k
        exact mul_nonpos_of_nonpos_of_nonneg negmul (by simp [Pi.single_apply,ite_nonneg])
      have impossible := up _ mem
      rw [map_smul,smul_eq_mul,show f (Pi.single j 1) = p j from rfl,
        div_mul_cancel₀ _ neg.ne] at impossible
      exact lt_irrefl _ impossible
    have win (i) : 0 < ∑ j, p j * g i j := by
      have h := basis f.toLinearMap (g i)
      refine lt_of_lt_of_eq ((pa.trans lt).trans (low (g i) ?_)) h.symm
      refine ⟨Pi.single i 1,?_,by simp [L,Pi.single_apply]⟩
      exact ⟨fun j => by simp [Pi.single_apply,ite_nonneg],by simp [Pi.single_apply]⟩
    obtain ⟨w,strict⟩ := approx g p nn win
    have pos : 0 < cost w := by
      by_contra! none
      have e : w = 0 := by
        funext j
        exact Nat.eq_zero_of_le_zero ((single_le_sum (f := w)
          (fun _ _ => Nat.zero_le _) (mem_univ j)).trans none)
      obtain ⟨i⟩ := ‹Nonempty I›
      have := strict i
      simp [e,total] at this
    obtain ⟨i,stop⟩ := blocked w pos
    exact stop.not_gt (strict i)
  rintro ⟨t,nn,sum,up⟩ w _
  by_contra! strict
  have pos : 0 < ∑ i, t i * total (g i) w := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < t i := by
      by_contra! bad
      have neg := sum_nonpos (s := univ) (fun j _ => bad j)
      linarith
    exact sum_pos' (fun j _ => mul_nonneg (nn j) (strict j).le)
      ⟨i,mem_univ _,mul_pos hi (strict i)⟩
  apply pos.not_ge
  simp only [total,mul_sum]
  rw [sum_comm]
  apply sum_nonpos
  intro j _
  have e := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (w j)) (up j)
  rw [mul_sum] at e
  exact le_trans (le_of_eq (sum_congr rfl fun i _ => mul_left_comm _ _ _)) e

theorem domination (r : D → ℝ) (s : I → D → ℝ) [Nonempty I] :
    (∀ w : D → ℕ, 0 < cost w → ∃ i, total r w ≤ total (s i) w) ↔
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 ∧
      ∀ j, r j ≤ ∑ i, t i * s i j := by
  have h := permanent (fun i j => r j - s i j)
  simp only [total,mul_sub,sum_sub_distrib,sub_nonpos,← sum_mul] at h
  unfold total
  rw [h]
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun e => by simp [e]

theorem stabilize (s : I → D → ℝ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ (i : I) (A : Finset I),
      (∀ x : Word D m, ∃ j ∈ A, total (s i) x.val ≤ total (s j) x.val) ↔
      ∀ x : D → ℕ, 0 < cost x → ∃ j ∈ A, total (s i) x ≤ total (s j) x := by
  let blocked := fun (i : I) (A : Finset I) (x : D → ℕ) =>
    ∃ j ∈ A, total (s i) x ≤ total (s j) x
  have witness (i : I) (A : Finset I) : ∃ x : D → ℕ,
      (∃ w, 0 < cost w ∧ ¬ blocked i A w) → 0 < cost x ∧ ¬ blocked i A x := by
    by_cases h : ∃ w, 0 < cost w ∧ ¬ blocked i A w
    · obtain ⟨x,hx⟩ := h
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose x hx using witness
  obtain ⟨N,high⟩ := (Set.finite_range (fun p : I × Finset I => cost (x p.1 p.2))).bddAbove
  refine ⟨N,?_⟩
  intro m le i A
  refine ⟨fun h w hw => ?_,fun h u => h u.val u.property.1⟩
  by_contra bad
  obtain ⟨pos,no⟩ := hx i A ⟨w,hw,bad⟩
  exact no (h ⟨x i A,pos,le_trans (high (Set.mem_range_self (i,A))) le⟩)

end Graviterra.Scores

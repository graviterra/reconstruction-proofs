module
public import TetraStereo.InfiniteRecovery
/-! # Graviterra · The mixed program for the common rational leading coefficient

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth.Mixed
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {d m n : ℕ} {S : Finset I} {h : I → ℕ} {v : J → ℕ}

variable [Fintype I] [Fintype J] {r : ℝ} {x : J → ℕ} {y : J → ℝ}

def MinCost (P N : J → Set I) (h : I → ℕ) (v : J → ℕ) (d : ℕ) (c : ℝ) :=
  (∃ y, Program P N h v y ∧ charge v d 0 y = c) ∧
    ∀ y, Program P N h v y → c ≤ charge v d 0 y

/-- ONE §3. Grade t means layer D-t, and the program uses the grade-zero
coordinates as forced zeros. Recovery attains the whole prescribed vector. -/
theorem leading [Nonempty I] (H : Profile P N univ p) (hd : ∀ j, Disjoint (P j) (N j)) :
    ∃ (h : I → ℕ) (v : J → ℕ) (W : ℝ → ℕ) (c : ℚ), Graded P N univ p h v ∧
      Digits.RealPrice P N W ∧ 0 < c ∧
      Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 (c:ℝ)) ∧
      MinCost P N h v p.length c ∧
      (∀ a X y, Sequence P N W a X →
        Tendsto (fun n => scaled v (a n) (X n)) atTop (𝓝 y) →
        Program P N h v y ∧ charge v p.length 0 y = c) ∧
      ∀ y, Program P N h v y → ∃ X : ℝ → J → ℕ,
        (∀ᶠ r in atTop, wins P N r (X r)) ∧
        Tendsto (fun r => scaled v r (X r)) atTop (𝓝 y) ∧
        Tendsto (fun r => ((∑ j, X r j:ℕ):ℝ)/r^(p.length-1)) atTop
          (𝓝 (charge v p.length 0 y)) := by
  obtain ⟨h,v,g⟩ := grade H
  obtain ⟨_,_,c,_,hc,_,⟨W,hw⟩,lim⟩ := Digits.horizon H hd
  have hl := lim W hw
  refine ⟨h,v,W,c,g,hw,hc,hl,⟨attain g hd hw hl,fun _ => lower g hd hw hl⟩,
    fun _ _ _ => accumulation g hd hl,fun _ hy => ?_⟩
  obtain ⟨X,hX,h⟩ := recovery g hd hy
  exact ⟨X,hX,h,charge_recover g h⟩

theorem safe_eventual [Nonempty I] {W : ℝ → ℕ} {m : ℕ}
    (g : Graded P N univ [m] h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hw : Digits.RealPrice P N W) :
    ∃ n : ℕ, 0 < n ∧ (∀ᶠ r in atTop, W r = n) ∧
      ∀ T, n ≤ T ↔ ∃ S : Finset J, S.card ≤ T ∧ (∀ j ∈ S, N j = ∅) ∧ ∀ i, ∃ j ∈ S, i ∈ P j := by
  have H (i) : h i = 1 := by
    have := g.high i (mem_univ _)
    exact (Nat.le_one_iff_eq_zero_or_eq_one.mp this).resolve_left (g.pos i (mem_univ _)).ne'
  have safe (j) : v j = 1 ↔ N j = ∅ := by
    rw [show (1:ℕ) = [m].length by rfl,g.safe]
    simp [Harm,Set.eq_empty_iff_forall_notMem]
  let R := fun T => ∃ S : Finset J, S.card ≤ T ∧ (∀ j ∈ S, N j = ∅) ∧ ∀ i, ∃ j ∈ S, i ∈ P j
  have ex : R (Fintype.card J) := by
    refine ⟨univ.filter (fun j => N j = ∅),card_filter_le _ _ |>.trans_eq (card_univ),
      fun _ e => (mem_filter.mp e).2,fun i => ?_⟩
    obtain ⟨j,hj,h'⟩ := g.own i (mem_univ _)
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,(safe j).mp (hj.trans (H i))⟩,h'⟩
  let n := Nat.find (show ∃ T, R T from ⟨_,ex⟩)
  have hs : R n := Nat.find_spec _
  obtain ⟨S,hS,hN,hP⟩ := hs
  have hn : 0 < n := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j,hj,_⟩ := hP i
    exact lt_of_lt_of_le (card_pos.mpr ⟨j,hj⟩) hS
  refine ⟨n,hn,?_,fun T => ⟨fun h => ⟨S,hS.trans h,hN,hP⟩,fun e => Nat.find_min' _ e⟩⟩
  filter_upwards [eventually_gt_atTop (n:ℝ)] with r hr
  have hr' : 0 < r := lt_trans (by positivity) hr
  have hle : W r ≤ n := by
    apply (hw r hr'.le n).mp
    refine ⟨fun j => if j ∈ S then 1 else 0,by simpa using hS,fun i _ => ?_⟩
    obtain ⟨j,hj,hp⟩ := hP i
    have hp' (a) : 0 ≤ ((if a ∈ S then 1 else 0 : ℕ):ℝ)*rowGap P N r i a := by
      by_cases e : a ∈ S
      · simp [e,rowGap,hN a e]; split <;> norm_num
      · simp [e]
    apply le_trans _ (single_le_sum (s:=univ) (fun a _ => hp' a) (mem_univ j))
    simp [hj,rowGap,hp]
  obtain ⟨x,hx,ht⟩ := optimum hw hr'.le
  let A := univ.filter (fun j => 0 < x j)
  have ca : A.card ≤ W r := by
    rw [←ht]
    calc
      _ = ∑ j, if 0 < x j then 1 else 0 := by simp [A]
      _ ≤ _ := sum_le_sum fun i _ => by split <;> omega
  have hm (j) (hj : j ∈ A) : N j = ∅ := by
    rw [←safe]
    rcases (g.bound j).eq_or_lt with he|lt
    · exact he
    have e : v j ≤ 0 := Nat.le_of_lt_succ lt
    have h₁ := one g hd hr' hx (by simp) j e
    have h₂ : suffix v x 1 = W r := by
      simp only [suffix,ite_eq_left (show v _ ≤ 1 from g.bound _),←Nat.cast_sum,ht]
    have h₃ : 1 ≤ (x j:ℝ) := by exact_mod_cast (show 1 ≤ x j from (mem_filter.mp hj).2)
    have h₄ : (W r:ℝ) ≤ n := by exact_mod_cast hle
    exact (hr.not_ge (h₄.trans' ((le_mul_of_one_le_left hr'.le h₃).trans (h₁.trans_eq h₂)))).elim
  apply le_antisymm hle
  apply Nat.find_min'
  refine ⟨A,ca,hm,fun i => ?_⟩
  by_contra! hh
  have hn' : ∑ j, (x j:ℝ)*rowGap P N r i j ≤ 0 := by
    apply sum_nonpos
    intro j _
    by_cases h : 0 < x j
    · rw [rowGap,ite_eq_right (hh j (mem_filter.mpr ⟨mem_univ _,h⟩))]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by split <;> linarith)
    · simp [Nat.eq_zero_of_not_pos h]
  exact one_pos.not_ge ((hx i).trans hn')

end Graviterra.Capped.Depth.Mixed

module
public import TetraStereo.AsymptoticFreeRows
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {v : J → ℝ}

omit [Fintype I] in
theorem untouched_of_zero (hx : ∀ j, 0 ≤ x j)
    (hz : ∀ i ∈ rest P N r S, score P N (-1) x i = 0) :
    own P N r S x = x := by
  ext j;unfold own;split
  · rfl
  next no =>
    obtain ⟨i,hi,hj⟩ := not_not.mp no
    have e : rowGap P N (-1) i j = 1 := by
      rcases hj with h|h <;> simp [rowGap,h]
    have le : x j * rowGap P N (-1) i j ≤ score P N (-1) x i := by
      apply single_le_sum _ (mem_univ j)
      intro l _
      apply mul_nonneg (hx l)
      unfold rowGap;split_ifs <;> norm_num
    rw [e,hz i hi,mul_one] at le
    exact (hx j).antisymm le

/-- Removing free rows leaves the same admissible corrections. This works
also for the terminal integer correction, including irrational thresholds. -/
theorem whole_iff (hr : 0 < r) (ha : IsAlgebraic ℚ r) :
    demand P N r S n y v ∈ closure (Down (whole P N r S) n) ↔
      ∃ M, Correct (block P N r S) M n (shortfall P N r S n y v) := by
  refine ⟨forget_free ha,?_⟩
  rintro ⟨M,law⟩
  obtain ⟨C,cp,lift⟩ := block_lift ha law
  let B := ∑ i, |demand P N r S n y v i|
  have bp : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  let D := size (rowGap P N r)
  have dp : 0 ≤ D := zero_le_one.trans (size_one _)
  let W := B+C+D*C
  have cw : C ≤ W := by unfold W;nlinarith
  obtain ⟨w,ok,big,slack,_⟩ := interior P N hr S W (cp.trans_le cw)
  rw [down_iff]
  intro ε e
  let η := min 1 (ε/C)
  have hp : 0 < η := lt_min one_pos (div_pos e cp)
  have hu : η ≤ 1 := min_le_left _ _
  have hl : C*η ≤ ε := (le_div_iff₀' cp).mp (min_le_right _ _)
  let δ := η*η^((minpoly ℚ r).natDegree-1)
  have hd : 0 < δ := by unfold δ;positivity
  have dl : δ ≤ 1 := (mul_le_of_le_one_right hp.le (pow_le_one₀ hp.le hu)).trans hu
  have h1 : C*η ≤ C := mul_le_of_le_one_right cp.le hu
  obtain ⟨x,nx,near,lo,off⟩ := lift δ η hd le_rfl hp hu w ok
    (fun j hj a => h1.trans (cw.trans (big _ hj a)))
  have nn := positive_of_counts nx
  have zn (j) : 0 ≤ (δ^n • x) j := mul_nonneg (pow_nonneg hd.le _) (nn j)
  have ownX := untouched_of_zero (r:=r) zn (S:=S) (P:=P) (N:=N)
    (fun i hi => by rw [score_scale,off _ _ hi,mul_zero])
  refine ⟨δ^n • x,⟨zn,fun h => by simpa [h] using nx⟩,fun i => ?_⟩
  by_cases hi : i ∈ S \ rest P N r S
  · rw [on_whole hi,ownX,score_scale]
    by_cases h : i ∈ blocked P N r S
    · have hc : i ∈ chargedSet P N r S := by
        by_contra no;exact hi.2 ⟨h,no⟩
      rw [demand_eq hc]
      linarith [lo _ hc]
    have le : demand P N r S n y v i ≤ B :=
      (le_abs_self _).trans (single_le_sum (f:=fun j => |demand P N r S n y v j|)
        (fun _ _ => abs_nonneg _) (mem_univ i))
    have g := score_near (P:=P) (N:=N) (r:=r) (x:=δ^(n+1) • x) (y:=w)
      (mul_nonneg cp.le hp.le) near i
    rw [score_scale,pow_succ,mul_right_comm] at g
    have hB : B ≤ δ^n*score P N r x i * δ := by
      have hD := mul_le_mul_of_nonneg_left h1 dp
      have s := slack i hi.1 h
      unfold W D at *
      linarith [(abs_le.mp g).1]
    have p : 0 ≤ δ^n*score P N r x i := nonneg_of_mul_nonneg_left (bp.trans hB) hd
    linarith [mul_le_of_le_one_right p dl]
  have off : evalR (whole P N r S) (δ^n • x) i = 0 := by
    unfold evalR;refine sum_eq_zero fun j _ => ?_
    unfold whole;rw [ite_eq_right (fun h => hi h.1),zero_mul]
  rw [off,demand,ite_eq_right hi,zero_add];exact e.le


end Graviterra.Capped.Peel

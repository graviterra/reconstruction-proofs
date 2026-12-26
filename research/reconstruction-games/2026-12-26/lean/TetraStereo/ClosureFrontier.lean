module
public import TetraStereo.ClosureRate
public import TetraStereo.ClosureDegree

@[expose] public section
/-!
# Graviterra • Exact threshold spectrum and the price of a critical layer

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Capped
open Graviterra.Absorption Finset
open scoped Classical

/-- The threshold spectrum, simultaneously with any fixed positive integer
growth order. The integer costs have matching constant-factor bounds. -/
theorem spectrum {r : ℝ} (pos : 0 < r) {h : ℕ} (power : 0 < h) :
    IsAlgebraic ℚ r ↔
    ∃ (R : Type) (_ : Fintype R) (C : Set (Option R) → Set (Option R)) (c B : ℝ),
      Closed C ∧ 0 < c ∧ 0 < B ∧ ∀ t, 0 ≤ t →
      (∀ n, Double.Guarantee C t n → t < r ∧ (r/2 ≤ t → c ≤ (r-t)^h*n)) ∧
      (t < r → ∃ n, Double.Guarantee C t n ∧ (r-t)^h*n ≤ B) := by
  refine ⟨fun alg => Menu.all_orders pos alg power,?_⟩
  rintro ⟨R,_,C,c,B,cl,_,_,rate⟩
  apply (release_degree (i := none) (A := Set.range some) cl pos ?_ ?_).1
  · intro t ht lt
    obtain ⟨n,ok,_⟩ := (rate t ht).2 lt
    exact ⟨n,ok⟩
  · rintro ⟨n,h⟩
    exact lt_irrefl r ((rate r pos.le).1 n h).1

variable {I J : Type} [Fintype I] [Fintype J] {P N : J → Set I} {r : ℝ}

theorem dimension_bound [Nonempty I] (pos : 0 < r)
    (below : ∀ t, 0 ≤ t → t < r → Positive P N t) (no : ¬ Positive P N r) :
    1 + max r (1/r) ≤ (Fintype.card I : ℝ) := by
  obtain ⟨x,left⟩ : ∃ x : Mix I, ∀ j, (∑ i, x.p i * rowGap P N r i j) ≤ 0 := by
    rcases Game.alternative (fun j i => rowGap P N r i j) with ⟨y,win⟩|good
    · exact False.elim (no ⟨_,y.nonneg,win⟩)
    · exact good
  have gainEach (i : I) : ∃ j, i ∈ P j := by
    obtain ⟨y,nn,win⟩ := below 0 le_rfl pos
    by_contra! miss
    apply (win i).not_ge
    exact sum_nonpos fun j _ => by simp [rowGap,miss]
  have low : 1 + 1/r ≤ (Fintype.card I : ℝ) := by
    have each (i : I) : x.p i * (1+r) ≤ r := by
      obtain ⟨j,hj⟩ := gainEach i
      have nn (a : I) : 0 ≤ x.p a * (rowGap P N r a j + r) := by
        refine mul_nonneg (x.nonneg _) ?_
        unfold rowGap
        split_ifs <;> linarith
      have le := single_le_sum (fun a _ => nn a) (mem_univ i)
      simp only [mul_add,sum_add_distrib,← sum_mul,x.prob] at le
      rw [show rowGap P N r i j = 1 by simp [rowGap,hj]] at le
      linarith [left j]
    have le := sum_le_sum (s := univ) (fun i _ => each i)
    simp only [← sum_mul,x.prob,one_mul,sum_const,card_univ,nsmul_eq_mul] at le
    rw [← le_sub_iff_add_le',div_le_iff₀ pos]
    linarith
  have high : 1 + r ≤ (Fintype.card I : ℝ) := by
    let t : ℝ := Fintype.card I - (1 : ℝ)
    have nonneg : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast
      (Nat.succ_le_of_lt (Fintype.card_pos (α := I))))
    by_contra! h
    have lt : t < r := by unfold t;linarith
    obtain ⟨y,ny,win⟩ := below t nonneg lt
    let w (i : I) : ℝ := if 0 < x.p i then 1 else 0
    have column (j : J) : (∑ i, w i * rowGap P N t i j) ≤ 0 := by
      by_cases hit : ∃ i, 0 < x.p i ∧ i ∉ P j ∧ i ∈ N j
      · obtain ⟨a,ha,miss,lossAt⟩ := hit
        have big (i : I) : 0 ≤ 1 - w i * rowGap P N t i j := by
          unfold w rowGap
          split_ifs <;> linarith
        have small := single_le_sum (fun i _ => big i) (mem_univ a)
        rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at small
        have eq : w a * rowGap P N t a j = -t := by simp [w,ha,rowGap,miss,lossAt]
        rw [eq] at small
        unfold t at *
        linarith
      · have nn (i : I) : 0 ≤ x.p i * rowGap P N r i j := by
          rcases (x.nonneg i).eq_or_lt with hz|hi
          · simp [← hz]
          by_cases g : i ∈ P j
          · simp [rowGap,g,hi.le]
          · have safe : i ∉ N j := fun hj => hit ⟨i,hi,g,hj⟩
            simp [rowGap,g,safe]
        apply sum_nonpos
        intro i _
        by_cases hi : 0 < x.p i
        · have hz := zero_profile nn (left j) i
          have miss : i ∉ P j := by
            intro g
            simp [rowGap,g,hi.ne'] at hz
          simp [w,hi,rowGap,miss];split <;> linarith
        · simp [w,hi]
    obtain ⟨i,hi⟩ := Game.pos_mass x
    have gt : 0 < ∑ a, w a * (∑ j, y j * rowGap P N t a j) :=
      sum_pos' (fun a _ => mul_nonneg (by unfold w;split <;> norm_num) (win a).le)
        ⟨i,mem_univ _,by simpa [w,hi] using win i⟩
    simp only [mul_sum] at gt
    rw [sum_comm] at gt
    apply gt.not_ge
    exact sum_nonpos fun j _ => by
      simpa only [mul_sum,mul_assoc,mul_left_comm,mul_comm] using
        mul_nonpos_of_nonneg_of_nonpos (ny j) (column j)
  rw [add_max]
  exact max_le high low

end Graviterra.Capped

module
public import TetraStereo.SmallSplit

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Game Graviterra.Construction
variable {n : ℕ} {α : ℝ}

theorem law_pos {t : ℝ} {f : Fin n → ℝ} (h : 0 < t) (hf : ∀ i, 0 < f i) :
    ∀ i, 0 < splitLaw t f i := by
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · exact h
  · refine Fin.cases ?_ (fun j => ?_) k
    · exact h
    · simpa only [splitLaw,Fin.cons_succ] using hf j

theorem second_gap (B : Mat n ℚ) (i : Fin (n+2)) (j : Fin n) :
    (splitTable B).gap α j.succ.succ i =
    (minimal B).gap α j.succ (Fin.cases 0 id i) :=
  Fin.cases (split_gap B j).1 (fun k => (split_gap B j).2 k) i

theorem row_heads (B : Mat n ℚ)
    (y : Vec n ℝ) (hy : (minimal B).colEqual y α) :
    ∑ j, splitLaw (y 0/2) (fun a => y a.succ) j * (splitTable B).gap α (Fin.succ 0) j = 0 ∧
    ∑ j, splitLaw (y 0/2) (fun a => y a.succ) j * (splitTable B).gap α 0 j = 0 := by
  have h := split_row_zero B y hy
  rw [Fin.sum_univ_succ] at h
  simp only [head_zero,head_tail] at h
  have hold (j : Fin n) :
      y j.succ * ((mixHead B j.succ : ℝ)/2 - α) =
      y j.succ * ((mixHead B j.succ : ℝ) - 2*α)/2 := by ring
  simp only [Fin.sum_univ_succ, splitLaw, Fin.cons_zero,Fin.cons_succ, gap,splitHead,
    splitTable,Fin.cases_zero,Fin.cases_succ,Fin.succ_inj,(Fin.succ_ne_zero _).symm,
    Fin.succ_ne_zero,ite_true,ite_false]
  simp only [Rat.cast_div,Rat.cast_ofNat,hold,← sum_div]
  constructor <;> linear_combination h / 2

theorem split_equal (B : Mat n ℚ) (h : (minimal B).Equalizers α) :
    (splitTable B).Equalizers α := by
  obtain ⟨x,y,hx,hy⟩ := h
  let t := x 0 / (n+1 : ℝ)
  have ht : 0 < t := div_pos (hx.1 0) (by positivity)
  have hte : (n+1 : ℝ) * t = x 0 := mul_div_cancel₀ _ (by positivity)
  have hn (i : Fin (n+2)) : ∃ j : Fin (n+2), j ≠ i := exists_ne i
  refine ⟨splitLaw t (fun i => x i.succ + t),splitLaw (y 0 / 2) (fun j => y j.succ),
    ⟨law_pos ht (fun i => add_pos (hx.1 _) ht),hn,?_⟩,
    ⟨law_pos (half_pos (hy.1 0)) (fun i => hy.1 _),fun i => ?_,?_⟩⟩
  · intro j
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ,← add_assoc]
    simp only [splitLaw,Fin.cons_zero,Fin.cons_succ,split_heads,second_gap]
    exact split_col_zero B x t hte _ hx
  · obtain ⟨j,hj⟩ := hn i
    exact ⟨j,hj.symm⟩
  · intro i
    refine Fin.cases (row_heads B y hy).2 (fun k => ?_) i
    refine Fin.cases (row_heads B y hy).1 (fun j => ?_) k
    have eq := hy.2.2 j.succ
    rw [Fin.sum_univ_succ] at eq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [splitLaw, Fin.cons_zero,Fin.cons_succ,(split_gap B j).1,(split_gap B j).2]
    linear_combination eq

end Graviterra.Absorption.Small

module
public import TetraStereo.GamePositive

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
open Game
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

private theorem int_scale (r : ℚ) {d : ℕ} (hd : r.den ∣ d) (hr : 0 < r) :
    ∃ n : ℕ, (n : ℝ) = d * (r : ℝ) := by
  obtain ⟨a,rfl⟩ := hd
  have h : 0 ≤ r.num := by
    have hn : (0:ℚ) ≤ r.num := by
      rw [← Rat.mul_den_eq_num];exact mul_nonneg hr.le (by positivity)
    exact_mod_cast hn
  refine ⟨r.num.toNat * a,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul, Rat.cast_def]
  have he : (r.num.toNat : ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg h
  rw [he]
  have hn : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  field_simp

omit [Nonempty I] [DecidableEq I] in
theorem integer_blocks (D Q : Matrix I I ℚ)
    (h : ∀ i j, 0 < D i j ∧ D i j < Q i j) :
    ∃ (d b : ℕ) (P N : I → I → ℕ), 0 < d ∧ 0 < b ∧ ∀ i j,
      0 < P i j ∧ P i j < N i j ∧ N i j ≤ b ∧
      (P i j:ℝ) = d * (D i j:ℝ) ∧ (N i j:ℝ) = d * (Q i j:ℝ) := by
  let f (z : I × I) := (D z.1 z.2).den * (Q z.1 z.2).den
  let d := ∏ z, f z
  have hd : 0 < d := prod_pos (fun z _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _))
  have hf (i j : I) : f (i,j) ∣ d := dvd_prod_of_mem f (mem_univ _)
  choose P hp using fun i j => int_scale (D i j)
    ((dvd_mul_right _ _).trans (hf i j)) (h i j).1
  choose N hn using fun i j => int_scale (Q i j)
    ((dvd_mul_left _ _).trans (hf i j)) ((h i j).1.trans (h i j).2)
  refine ⟨d,(∑ z : I × I, N z.1 z.2)+1,P,N,hd,Nat.succ_pos _, fun i j =>
    ⟨?_,?_,?_,hp i j,hn i j⟩⟩
  · have e : (0:ℝ) < P i j := by rw [hp];exact mul_pos (by positivity) (by exact_mod_cast (h i j).1)
    exact_mod_cast e
  · have e : (P i j:ℝ) < N i j := by
      rw [hp,hn];exact mul_lt_mul_of_pos_left (by exact_mod_cast (h i j).2) (by positivity)
    exact_mod_cast e
  · exact Nat.le.step (single_le_sum (f := fun z : I × I => N z.1 z.2)
      (fun _ _ => Nat.zero_le _) (mem_univ (i,j)))

def bit (p : ℕ) (k : ℕ) : ℝ := if k < p then 1 else 0

theorem bit_sum {p b : ℕ} (h : p ≤ b) :
    ∑ k : Fin b, bit p k = (p:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add]
  have f : ∑ k ∈ range p, bit p k = (p:ℝ) := by
    rw [sum_congr rfl (f := bit p) (g := fun _ => (1:ℝ)) (fun k hk => by simp [bit,mem_range.mp hk])]
    simp
  rw [f];simp [bit]

variable {b : ℕ} [NeZero b]
omit [Nonempty I] [Fintype I] [DecidableEq I] in
def coded (b : ℕ) [NeZero b] (P N : I → I → ℕ) : Game (I × Fin b) (I × Fin b) where
  loop i j := N i.1 j.1 ≤ (i.2+j.2).val
  reward i j := if (i.2+j.2).val < P i.1 j.1 then 1 else 0

omit [Nonempty I] [Fintype I] [DecidableEq I] in
theorem coded_gap (P N : I → I → ℕ) (α : ℝ) (i j : I) (k l : Fin b)
    (h : P i j < N i j) :
    (coded b P N).gap α (i,k) (j,l) =
      bit (P i j) (k+l).val - α * bit (N i j) (k+l).val := by
  by_cases e : N i j ≤ (k+l).val
  · simp [gap,coded,bit,e,not_lt.mpr e,not_lt.mpr (h.le.trans e)]
  · simp [gap,coded,bit,e,not_le.mp e,apply_ite Rat.cast]

omit [Nonempty I] [Fintype I] [DecidableEq I] in
theorem block_coded (P N : I → I → ℕ) (α : ℝ) (i j : I) (l : Fin b)
    (h : P i j < N i j) (hb : N i j ≤ b) :
    (∑ k, (coded b P N).gap α (i,k) (j,l)) =
      (P i j:ℝ) - α * N i j := by
  have B (v : ℕ) (hv : v ≤ b) : ∑ k : Fin b, bit v (k+l).val = (v:ℝ) :=
    (Equiv.sum_comp (Equiv.addRight l) (fun k => bit v k.val)).trans (bit_sum hv)
  simp only [coded_gap P N α i j _ l h,sum_sub_distrib,← mul_sum,B _ hb,B _ (h.le.trans hb)]

end Graviterra.Absorption


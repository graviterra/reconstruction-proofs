module
public import TetraStereo.InfiniteLower
/-! # Graviterra · A strict perturbation with no change in the integral terminal block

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

def buffer (v : J → ℕ) (j : J) : ℝ :=
  if 1 < v j then (Fintype.card J+1:ℝ)^v j else 0

def perturb (v : J → ℕ) (y : J → ℝ) (δ : ℝ) (j : J) := y j + δ * buffer v j

omit [Fintype I] in
theorem buffer_pos (v : J → ℕ) (j : J) : 0 ≤ buffer v j := by unfold buffer;split <;> positivity

omit [Fintype I] in
theorem gain_plus (P : J → Set I) (v : J → ℕ) (y : J → ℝ) (δ : ℝ) (i : I) (t : ℝ) (n : ℕ) :
    gainAt P v (perturb v y δ) i t n = gainAt P v y i t n + δ*gainAt P v (buffer v) i t n := by
  rw [gainAt,gainAt,gainAt,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold perturb
  split <;> ring

theorem slack (g : Graded P N univ p h v) (i) (hi : 1 < h i) :
    0 < margin P N h v 0 (buffer v) i := by
  obtain ⟨j,hj,hp⟩ := g.own i (mem_univ _)
  let c := (Fintype.card J+1:ℝ)
  have hc : 0 < c := by unfold c;positivity
  have he : c^h i ≤ gainAt P v (buffer v) i 0 (h i) := by
    have nn (a) : 0 ≤ if i ∈ P a then buffer v a*(0:ℝ)^(h i-v a) else 0 := by
      split
      · exact mul_nonneg (buffer_pos v a) (by positivity)
      · exact le_rfl
    apply le_trans _ (single_le_sum (s:=univ) (fun a _ => nn a) (mem_univ j))
    simp [hp,hj,buffer,hi,c]
  have hl : gainAt N v (buffer v) i 0 (h i-1) ≤ Fintype.card J * c^(h i-1) := by
    have le (a) : (if i ∈ N a then buffer v a*(0:ℝ)^(h i-1-v a) else 0) ≤ c^(h i-1) := by
      split
      · rename_i ha
        have e := g.loss i (mem_univ _) a ha
        rw [buffer]
        split
        · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
            |>.trans (pow_le_pow_right₀ (by simp) (show v a ≤ h i-1 by omega))
        · simp only [zero_mul];positivity
      · positivity
    simpa [gainAt] using sum_le_sum (s:=univ) (fun a _ => le a)
  have e : (Fintype.card J:ℝ)*c^(h i-1) < c^h i := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right
      (show (Fintype.card J:ℝ) < c by unfold c;linarith)
      (show 0 < c^(h i-1) by positivity))
    rw [←pow_succ',Nat.sub_add_cancel (show 1 ≤ h i by omega)]
  exact sub_pos.mpr (hl.trans_lt (e.trans_le he))

variable {δ : ℝ}

theorem strict (g : Graded P N univ p h v) (hy : Program P N h v y) (hδ : 0 < δ)
    (i) (hi : 1 < h i) : demand h 0 i < margin P N h v 0 (perturb v y δ) i := by
  have e := mul_pos hδ (slack g i hi)
  have f := hy.feasible i
  rw [margin,gain_plus,gain_plus]
  unfold margin at e f
  linarith

omit [Fintype I] in
theorem perturb_lim (v : J → ℕ) (y : J → ℝ) :
    Tendsto (perturb v y) (𝓝[>] (0:ℝ)) (𝓝 y) := by
  have h : Continuous (perturb v y) := by unfold perturb;fun_prop
  have he : perturb v y 0 = y := by ext j;simp [perturb]
  simpa only [he] using (h.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto

end Graviterra.Capped.Depth.Mixed

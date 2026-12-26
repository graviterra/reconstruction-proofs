module
public import TetraStereo.InfiniteRescale
/-! # Graviterra · A uniform residual estimate for every competitive family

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

def suffix (v : J → ℕ) (x : J → ℕ) (n : ℕ) :=
  ∑ j, if v j ≤ n then (x j:ℝ) else 0

theorem one (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hr : 0 < r) (hw : wins P N r x) (hn : n < p.length)
    (j) (hj : v j ≤ n) : x j*r ≤ suffix v x (n+1) := by
  obtain ⟨i,_,he,hi⟩ := g.back j (hj.trans_lt hn)
  have le (k) : (x k:ℝ)*rowGap P N r i k + (if k=j then x j*r else 0) ≤
      if v k ≤ n+1 then (x k:ℝ) else 0 := by
    by_cases hp : i ∈ P k
    · have hk : v k ≤ n+1 := (g.gain i (mem_univ _) _ hp).trans (by omega)
      have ne : k ≠ j := fun e => Set.disjoint_left.mp (hd j) (e ▸ hp) hi
      simp [hk,rowGap,hp,ne]
    · by_cases e : k = j
      · subst k;simp [rowGap,hp,hi,show v j ≤ n+1 by omega]
      simp only [rowGap,ite_eq_right hp,ite_eq_right e,add_zero]
      apply le_trans (b:=0)
      · split
        · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr hr.le)
        · simp
      · split <;> positivity
  have H := sum_le_sum (s:=univ) fun k _ => le k
  rw [sum_add_distrib] at H
  simp only [sum_ite_eq',mem_univ,ite_true] at H
  exact (le_add_of_nonneg_left (zero_le_one.trans (hw i))).trans H

theorem step_bound (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hr : 0 < r) (hw : wins P N r x) (hn : n < p.length) :
    suffix v x n*r ≤ (Fintype.card J+1:ℝ)*suffix v x (n+1) := by
  have nn : 0 ≤ suffix v x (n+1) := sum_nonneg fun j _ => by split <;> positivity
  have he (j) : (if v j ≤ n then (x j:ℝ) else 0)*r ≤ suffix v x (n+1) := by
    split
    · exact one g hd hr hw hn _ (by assumption)
    · rwa [zero_mul]
  unfold suffix
  rw [sum_mul,add_mul,one_mul]
  apply le_trans _ (le_add_of_nonneg_right nn)
  simpa [suffix] using sum_le_sum (s:=univ) (fun j _ => he j)

theorem bounded (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hr : 0 < r) (hw : wins P N r x) (hn : n ≤ p.length) :
    suffix v x n * r^(p.length-n) ≤
      (Fintype.card J+1:ℝ)^(p.length-n) * (∑ i, (x i:ℝ)) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    simp only [suffix,g.bound _,ite_true,Nat.sub_self,pow_zero,mul_one,one_mul,le_refl]
  | of_succ n hn ih =>
    have hh := step_bound g hd hr hw hn
    rw [show p.length-n=p.length-(n+1)+1 by omega,pow_succ',pow_succ',←mul_assoc,mul_assoc _ _ (∑ i, (x i:ℝ))]
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left ih (by positivity))

theorem box (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hr : 0 < r) (hw : wins P N r x) (j) :
    scaled v r x j ≤ (Fintype.card J+1:ℝ)^p.length * ((∑ i, (x i:ℝ))*r/r^p.length) := by
  have he : (x j:ℝ) ≤ suffix v x (v j) := by
    have hh := single_le_sum (s:=univ) (f:=fun i => if v i ≤ v j then (x i:ℝ) else 0)
      (fun _ _ => by split <;> positivity) (mem_univ j)
    simpa [suffix] using hh
  have h₁ := (mul_le_mul_of_nonneg_right he (pow_nonneg hr.le (p.length-v j))).trans
    (bounded g hd hr hw (g.bound j))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1 ≤ (Fintype.card J+1:ℝ) by simp)
      (Nat.sub_le p.length (v j))) (by positivity))
  rw [scaled,←mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = ((x j:ℝ)*r^(p.length-v j))*r := by
      nth_rw 1 [show r^p.length = r^(v j)*r^(p.length-v j) from
        by rw [←pow_add,Nat.add_sub_of_le (g.bound j)]]
      rw [←mul_assoc,div_mul_cancel₀ _ (by positivity)];ring
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right h₂ hr.le

end Graviterra.Capped.Depth.Mixed

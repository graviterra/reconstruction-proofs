module
public import TetraStereo.SweepTransfer

@[expose] public section
/-!
# Graviterra · Distinct integer crossing times
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset
open scoped Classical Polynomial
open Polynomial (C X)
variable {d n : ℕ} {S : Finset ℕ}
set_option maxHeartbeats 850000


def start (n : ℕ) (w : ℕ → ℕ) : Test :=
  ∑ i ∈ range n, (w i:ℝ) • node i

lemma startEval (n : ℕ) (w : ℕ → ℕ) (f : ℝ[X]) :
    start n w f = ∑ i ∈ range n, (w i:ℝ) * node i f := by
  simp [start,LinearMap.sum_apply]

lemma initial {w : ℕ → ℕ} (pos : ∀ i, 0 < w i) (nd : d < n) :
    pool d n (start n w) ⊆ plain d n := by
  intro S hS
  obtain ⟨sub,card,f,df,z,p⟩ := mem_pool.mp hS
  have row' : ∀ i ∈ range n, row n (start n w) i = node i :=
    fun _ hi => ite_eq_right (mem_range.mp hi).ne
  have p' : ∀ i ∈ range n, i ∉ S → 0 < node i f := by
    intro i hi out
    rw [← row' _ hi]
    exact p _ (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))) out
  have non : n ∉ S := by
    intro mem
    have eq := z n mem
    rw [row,ite_eq_left rfl,startEval] at eq
    apply ne_of_gt _ eq
    obtain ⟨i,hi,out⟩ := missing (show S.card < n by omega)
    apply sum_pos'
    · intro j hj
      apply mul_nonneg (Nat.cast_nonneg _)
      by_cases h : j ∈ S
      · rw [← row' _ hj,z j h]
      exact (p' j hj h).le
    exact ⟨i,hi,mul_pos (Nat.cast_pos.mpr (pos i)) (p' i hi out)⟩
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨old sub non,card⟩,f,df,
    fun i hi => by rw [← row' _ (old sub non hi),z _ hi],p'⟩

def z (S : Finset ℕ) (i : ℕ) : ℤ := ∏ j ∈ S, ((i:ℤ)-j)
def den (d n : ℕ) := ∏ S ∈ (range n).powersetCard d, z S n
def time (d n : ℕ) (w : ℕ → ℕ) (S : Finset ℕ) :=
  -(∏ T ∈ ((range n).powersetCard d).erase S, z T n) *
    (∑ i ∈ range n, (w i:ℤ) * z S i)

lemma castZ (S : Finset ℕ) (i : ℕ) : (z S i:ℝ) = node i (g S) := by
  rw [root,z]
  push_cast
  rfl

lemma denPos (d n : ℕ) : 0 < (den d n:ℝ) := by
  rw [den,Int.cast_prod]
  apply prod_pos
  intro S hS
  rw [castZ]
  exact positive (mem_powersetCard.mp hS).1

lemma before (w : ℕ → ℕ) (hS : S ∈ (range n).powersetCard d) :
    (time d n w S:ℝ) * node n (g S) = -(den d n:ℝ) * start n w (g S) := by
  rw [time,den,←mul_prod_erase _ _ hS,startEval]
  push_cast
  simp only [castZ]
  ring

lemma distinct (nd : d < n) :
    ∃ w : ℕ → ℕ, (∀ i, 0 < w i) ∧
    (∀ S ∈ (range n).powersetCard d, time d n w S ≠ 0) ∧
    ∀ S ∈ (range n).powersetCard d, ∀ T ∈ (range n).powersetCard d,
      time d n w S = time d n w T → S = T := by
  let Q := (range n).powersetCard d
  let f := fun S : Finset ℕ => fun i : ℕ => node i (g S) / node n (g S)
  let V : Finset (ℕ → ℝ) := insert 0 (Q.image f)
  obtain ⟨w,pos,sep⟩ := LinearBound.distinguish (range n) V
  have live : ∀ S ∈ Q, f S ∈ V := fun S hS => mem_insert_of_mem (mem_image_of_mem _ hS)
  have supp : ∀ S ∈ Q, ∀ i, f S i = 0 ↔ i ∈ S := by
    intro S hS i
    have nz := (positive (mem_powersetCard.mp hS).1).ne'
    simp only [f,div_eq_zero_iff,nz,or_false,zeros]
  have u : ∀ S ∈ Q, (∑ i ∈ range n, (w i:ℝ) * f S i) =
      (time d n w S:ℝ) / -(den d n:ℝ) := by
    intro S hS
    have divs : (∑ i ∈ range n, (w i:ℝ) * f S i) = start n w (g S) / node n (g S) := by
      simp only [f,div_eq_mul_inv,startEval,sum_mul,mul_assoc]
    rw [divs]
    apply (div_eq_div_iff (positive (mem_powersetCard.mp hS).1).ne'
      (neg_ne_zero.mpr (denPos d n).ne')).mpr
    rw [before w hS,mul_comm]
  refine ⟨w,pos,?_,?_⟩
  · intro S hS e
    obtain ⟨i,hi,out⟩ := missing (show S.card < n by
      rw [(mem_powersetCard.mp hS).2]; exact nd)
    apply out
    apply (supp _ hS i).mp
    exact sep _ (live _ hS) 0 (mem_insert_self _ _) (by simp [u S hS,e]) _ hi
  intro S hS T hT e
  have eq := sep _ (live _ hS) _ (live _ hT) (by rw [u S hS,u T hT,e])
  ext i
  by_cases hi : i ∈ range n
  · rw [← supp _ hS i,← supp _ hT i,eq i hi]
  exact iff_of_false (fun h => hi ((mem_powersetCard.mp hS).1 h))
    (fun h => hi ((mem_powersetCard.mp hT).1 h))

def moving (d n : ℕ) (w : ℕ → ℕ) (t : ℕ) : Test :=
  (2*(den d n:ℝ)) • start n w + (2*(t:ℝ)+1) • node n

lemma movingEq (w : ℕ → ℕ) (t : ℕ) (hS : S ∈ (range n).powersetCard d) :
    moving d n w t (g S) =
      (2*(t:ℝ)+1-2*(time d n w S:ℝ)) * node n (g S) := by
  simp only [moving,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [sub_mul,mul_assoc 2 (time d n w S:ℝ),before w hS]
  ring

lemma movingSign (w : ℕ → ℕ) (t : ℕ) (hS : S ∈ (range n).powersetCard d) :
    (time d n w S ≤ t → 0 < moving d n w t (g S)) ∧
    ((t:ℤ) < time d n w S → moving d n w t (g S) < 0) := by
  rw [movingEq w t hS]
  have pos := positive (mem_powersetCard.mp hS).1
  constructor
  · intro le
    apply mul_pos _ pos
    rw [sub_pos]
    exact_mod_cast (show 2 * time d n w S < 2*(t:ℤ)+1 by omega)
  intro lt
  apply mul_neg_of_neg_of_pos _ pos
  rw [sub_neg]
  exact_mod_cast (show 2*(t:ℤ)+1 < 2 * time d n w S by omega)

lemma movingGen (d n : ℕ) (w : ℕ → ℕ) (t : ℕ) : generic d n (moving d n w t) := by
  intro S hS
  obtain ⟨a,b⟩ := movingSign w t hS
  exact (le_or_gt (time d n w S) t).elim (fun h => (a h).ne') (fun h => (b h).ne)

end Graviterra.Sweep
end


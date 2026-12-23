module
public import TetraStereo.Extremal
public import TetraStereo.Maximal
public import TetraStereo.Translate

@[expose] public section
/-!
# Graviterra · The integer extrema as actual suprema
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset
open Replication.FiniteBudget Graviterra.Uniform Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 900000

open Graviterra.Extension

def integerRow (g : (D → ℤ) →ₗ[ℤ] ℤ) : D → ℝ :=
  fun i => g (Pi.single i 1)

lemma reprTotal (g : (D → ℤ) →ₗ[ℤ] ℤ) (x : D → ℕ) :
    total (integerRow g) x = (g (fun j => (x j : ℤ)) : ℝ) := by
  conv => rhs; arg 1; rw [pi_eq_sum_univ' (fun j => (x j : ℤ))]
  simp only [total,integerRow,map_sum,map_smul,smul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

lemma as_word {p : D → ℤ} (pos : ∀ i, 0 < p i) (costP : (∑ i, p i) < (N : ℤ)+1) :
    ∃ x : D → ℕ, (∀ i, (x i : ℤ) = p i) ∧ cost x ≤ N := by
  refine ⟨fun i => (p i).toNat,fun i => Int.toNat_of_nonneg (pos i).le,?_⟩
  have le : ∑ i, p i ≤ (N:ℤ) := by omega
  unfold cost
  have e : ∀ i, ((p i).toNat:ℤ) = p i := fun i => Int.toNat_of_nonneg (pos i).le
  have same : ((∑ i, (p i).toNat : ℕ):ℤ) ≤ N := by simpa only [Nat.cast_sum,e] using le
  exact_mod_cast same

theorem layer_cost {n m k : ℕ} (lay : Layer ((N:ℤ)+1) n m 1 k) :
    m ≤ J n N := by
  obtain ⟨D,I,W,_,_,_,s,l,g,v,q,nd,nm,rw1,_,vp,qp,_,_,vb,qb,_,pv,pq,only,_⟩ := lay
  have neW : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := neW
  let f := fun i => integerRow (g i)
  have h : Critical N f := by
    constructor
    · intro x _ le win
      let p := fun j => (x j : ℤ)
      have bound : (∑ j, p j) ≤ (N : ℤ) := by unfold p; exact_mod_cast le
      have strict (i) : 0 < g i p := by
        have pos := win i
        unfold f at pos
        rw [reprTotal] at pos
        exact_mod_cast pos
      obtain ⟨w,e⟩ := only p (by omega) strict
      rw [e,qb] at bound
      omega
    intro i
    obtain ⟨x,hx,xl⟩ := as_word (vp i) (vb i)
    refine ⟨x,?_,xl,?_⟩
    · have pos : 0 < x s := by have := hx s; have := vp i s; omega
      exact pos.trans_le (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ s))
    intro j ne
    unfold f
    rw [reprTotal,funext hx]
    exact_mod_cast pv j i ne
  have exit : ExitBy (N+1) f := by
    let x := fun i => (q u i).toNat
    have hx : ∀ i, (x i:ℤ) = q u i := fun i => Int.toNat_of_nonneg (qp u i).le
    have e : cost x = N+1 := by
      have t : ((cost x:ℕ):ℤ) = (N:ℤ)+1 := by
        simp only [cost,Nat.cast_sum,hx,qb]
      omega
    refine ⟨x,by omega,e.le,fun i => ?_⟩
    unfold f
    rw [reprTotal,funext hx]
    exact_mod_cast pq i u
  obtain ⟨z,hz⟩ := strict_exit h exit
  rw [←nd,←nm]
  exact le_J z hz

lemma max_eq {d N : ℕ} (dim : 2 ≤ d) (lo : 2^d-2 ≤ J d N) :
    J d N = 2^d-2 ∧ H d N = 2^d-2 := by
  have := upper_limit dim N
  omega

theorem every_rank_one (d N : ℕ) (dim : 4 ≤ d) (time : 9*d+20 ≤ N) :
    J d N = 2^d-2 ∧ H d N = 2^d-2 :=
  max_eq (by omega) (layer_cost (Ceiling.one_seed d 0 _ dim (by omega)))

theorem all_offsets (d a b c : ℕ) (dim : 5 ≤ d) :
    let N := 9*d + 11 + 11*a + 7*b + 3*c
    J d N = 2^d-2 ∧ H d N = 2^d-2 := by
  intro N
  apply max_eq (by omega)
  apply layer_cost (k:=0)
  apply Ceiling.five_seed _ _ _ dim (by omega)
  exact ⟨a,b,c,by unfold N; omega⟩

theorem all_four (a b c : ℕ) :
    let N := 29 + 11*a + 7*b + 3*c
    J 4 N = 14 ∧ H 4 N = 14 := by
  intro N
  apply max_eq (d:=4) (by decide)
  apply layer_cost (k:=0)
  rw [show (N:ℤ)+1 = Replication.Fourteen.T a b c by unfold N Replication.Fourteen.T; omega]
  exact seed_four_offsets a b c 0 (Nat.zero_le c)

theorem three_lower (N : ℕ) (time : 3 ≤ N) : 5 ≤ J 3 N ∧ 5 ≤ H 3 N := by
  have b := cube 3 N 2 (by decide) (by decide) (by omega)
  have eq : B (3-(2*2-1)) (N-(2*2-2)) = 1 := by simp [B]
  rw [eq] at b
  exact ⟨b,le_trans b (upper 3 N).1⟩

theorem two (N : ℕ) (time : 0 < N) : J 2 N = 2 ∧ H 2 N = 2 := by
  let v : Fin 2 → Fin 2 → ℝ := ![![0,1],![1,1-(N:ℝ)]]
  have h : Critical N v := by
    constructor
    · intro x _ le win
      have a := win 0
      have b := win 1
      simp [v,total,Fin.sum_univ_succ] at a b
      simp [cost,Fin.sum_univ_succ] at le
      have pos : 1 ≤ (x 1:ℝ) := by exact_mod_cast (show 1 ≤ x 1 by omega)
      have bound : (x 0:ℝ) + x 1 ≤ N := by exact_mod_cast le
      nlinarith [mul_le_mul_of_nonneg_left pos (Nat.cast_nonneg (α:=ℝ) N)]
    intro i
    fin_cases i
    · refine ⟨![1,0],by decide,?_,?_⟩
      · simpa [cost,Fin.sum_univ_succ] using (show 1 ≤ N by omega)
      intro j ne
      fin_cases j <;> simp_all [v,total,Fin.sum_univ_succ]
    refine ⟨![0,1],by decide,?_,?_⟩
    · simpa [cost,Fin.sum_univ_succ] using (show 1 ≤ N by omega)
    intro j ne
    fin_cases j <;> simp_all [v,total,Fin.sum_univ_succ]
  have e : ExitBy (N+1) v := by
    refine ⟨![N,1],?_,?_,?_⟩
    · simp [cost,Fin.sum_univ_succ]
    · simp [cost,Fin.sum_univ_succ]
    intro i
    fin_cases i <;> simp [v,total,Fin.sum_univ_succ]
  obtain ⟨u,t⟩ := strict_exit h e
  have b := le_J u t
  simp only [Fintype.card_fin] at b
  exact max_eq (d:=2) (by decide) b

#print axioms every_rank_one
#print axioms all_four
#print axioms two
end Graviterra.Frontier

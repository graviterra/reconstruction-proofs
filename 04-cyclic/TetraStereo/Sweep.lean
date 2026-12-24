module
public import TetraStereo.SweepTimes
public import TetraStereo.SweepPack

@[expose] public section
/-!
# Graviterra · Sweeping an integer row through the cyclic configuration
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset
open scoped Classical Polynomial
open Polynomial (C X)
variable {d n : ℕ} {S : Finset ℕ}
set_option maxHeartbeats 850000


lemma beginning {w : ℕ → ℕ} (nd : d < n) (pos : ∀ i, 0 < w i)
    (nz : ∀ S ∈ (range n).powersetCard d, time d n w S ≠ 0) :
    pool d n (moving d n w 0) ⊆ plain d n := by
  intro S hS
  apply initial pos nd
  apply transfer nd (movingGen _ _ _ _) hS
  intro R hR _
  have den' := neg_neg_of_pos (denPos d n)
  have root' := positive (mem_powersetCard.mp hR).1
  have eq := before w hR
  obtain ⟨a,b⟩ := movingSign w 0 hR
  rcases lt_or_gt_of_ne (nz R hR) with before'|after'
  · apply mul_pos (a (by omega))
    by_contra! non
    have h := mul_nonneg_of_nonpos_of_nonpos den'.le non
    rw [← eq] at h
    exact h.not_gt (mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr before') root')
  apply mul_pos_of_neg_of_neg (b (by omega))
  by_contra! nn
  have h := mul_nonpos_of_nonpos_of_nonneg den'.le nn
  rw [← eq] at h
  exact h.not_gt (mul_pos (Int.cast_pos.mpr after') root')

lemma endpoint (w : ℕ → ℕ) (nd : d < n) :
    ∃ t, pool d n (node n) ⊆ pool d n (moving d n w t) := by
  have ex : ((range n).powersetCard d).Nonempty :=
    ⟨range d,mem_powersetCard.mpr ⟨range_mono nd.le,card_range _⟩⟩
  obtain ⟨R,_,high⟩ := exists_max_image _ (time d n w) ex
  refine ⟨(time d n w R).toNat,?_⟩
  intro S hS
  have gen : generic d n (node n) := fun _ h => (positive (mem_powersetCard.mp h).1).ne'
  apply transfer nd gen hS
  intro T hT _
  have := high _ hT
  exact mul_pos (positive (mem_powersetCard.mp hT).1) ((movingSign w _ hT).1 (by omega))

lemma crossing {w : ℕ → ℕ} (nd : d < n)
    (inj : ∀ S ∈ (range n).powersetCard d, ∀ T ∈ (range n).powersetCard d,
      time d n w S = time d n w T → S = T) (t : ℕ) :
    ∃ D ⊆ range (n+1), D.card = d+1 ∧
      (pool d n (moving d n w (t+1))).filter (fun S => ¬ S ⊆ D) ⊆ pool d n (moving d n w t) := by
  obtain ⟨R,hR,uniq⟩ : ∃ R ∈ (range n).powersetCard d, ∀ T ∈ (range n).powersetCard d,
      time d n w T = t+1 → T = R := by
    by_cases ex : ∃ R ∈ (range n).powersetCard d, time d n w R = t+1
    · obtain ⟨R,hR,e⟩ := ex
      exact ⟨R,hR,fun T hT f => inj _ hT _ hR (f.trans e.symm)⟩
    exact ⟨range d,mem_powersetCard.mpr ⟨range_mono nd.le,card_range _⟩,
      fun T hT f => (ex ⟨T,hT,f⟩).elim⟩
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hR
  have e : n ∉ R := fun h => (lt_irrefl n) (mem_range.mp (sub h))
  refine ⟨insert n R,insert_subset (mem_range.mpr (Nat.lt_succ_self _))
    (sub.trans (range_mono (Nat.le_succ _))),by rw [card_insert_of_notMem e,card],?_⟩
  intro S h
  obtain ⟨hS,out⟩ := mem_filter.mp h
  apply transfer nd (movingGen _ _ _ _) hS
  intro T hT inc
  have ne : time d n w T ≠ t+1 := fun a => out (uniq _ hT a ▸ inc)
  obtain ⟨a,b⟩ := movingSign w t hT
  obtain ⟨c,l⟩ := movingSign w (t+1) hT
  rcases lt_or_gt_of_ne ne with before'|after'
  · exact mul_pos (c (by omega)) (a (by omega))
  exact mul_pos_of_neg_of_neg (l (by omega)) (b (by omega))

lemma integral (d n : ℕ) (w : ℕ → ℕ) (t : ℕ) :
    ∃ v : ℕ → ℤ, ∀ f : ℝ[X],
      moving d n w t f = ∑ i ∈ range (n+1), (v i : ℝ) * node i f := by
  refine ⟨fun i => if i = n then 2*t+1 else 2 * den d n * w i,?_⟩
  intro f
  simp only [moving,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,startEval,
    sum_range_succ,ite_true,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    Int.cast_ofNat]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [ite_eq_right (mem_range.mp hi).ne]
  push_cast
  ring

/-- Integers encode the evaluations of polynomials of degree at most d, with the last
test moving through a sequence of generic chambers. When the number of positive
patterns first exceeds k, all newly added patterns fit in one (d+1)-set. -/
theorem sweep (d p k : ℕ) (hd : 2 ≤ d) (hk : d < k) (hp : d < p)
    (enough : k < Graviterra.Cyclic.F d p) :
    ∃ n : ℕ, d+1 < n ∧ n ≤ p ∧ ∃ a : ℕ → Fin (d+1) → ℤ,
      (∀ T ⊆ Finset.range n, T.card = d+1 → ∀ x, (∀ i ∈ T, value a x i = 0) → x = 0) ∧
      ∃ V : Finset (Finset ℕ), (∀ S, S ∈ V ↔ S ⊆ Finset.range n ∧ S.card = d ∧ valid a n S) ∧
      k < V.card ∧ ∃ D ⊆ Finset.range n, D.card = d+1 ∧ V.card - k ≤ (V.filter (· ⊆ D)).card := by
  obtain ⟨n,nd,np,small,large⟩ := first hd hk hp enough
  obtain ⟨w,pos,nz,inj⟩ := distinct nd
  let U := fun t => pool d n (moving d n w t)
  have reach : ∃ t, k < (U t).card := by
    obtain ⟨t,inc⟩ := endpoint w nd
    exact ⟨t,large.trans_le (card_le_card inc)⟩
  have gt := Nat.find_spec reach
  have le : (U 0).card ≤ k := (card_le_card (beginning nd pos nz)).trans small
  have ne : Nat.find reach ≠ 0 := by
    intro eq
    rw [eq] at gt
    exact le.not_gt gt
  let t := Nat.find reach - 1
  have eq : t+1 = Nat.find reach := by dsimp [t]; omega
  have early : (U t).card ≤ k := by
    by_contra! e
    have h := Nat.find_min' reach e
    omega
  obtain ⟨D,hD,card,inc⟩ := crossing nd inj t
  obtain ⟨v,hv⟩ := integral d n w (t+1)
  obtain ⟨a,full,criteria⟩ := pack v _ hv (movingGen d n w (t+1))
  refine ⟨n+1,by omega,np,a,full,U (t+1),criteria,eq.symm ▸ gt,D,hD,card,?_⟩
  have total := card_filter_add_card_filter_not (s:=U (t+1)) (fun S => S ⊆ D)
  have high : ((U (t+1)).filter (fun S => ¬ S ⊆ D)).card ≤ k :=
    (card_le_card inc).trans early
  omega

#print axioms sweep

end Graviterra.Sweep
end


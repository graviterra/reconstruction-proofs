module

public import TetraStereo.ThresholdLaw
public import TetraStereo.Credit
public import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Nested common-threshold orientations on bipartite graphs

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A finite grid realizes all marginal probabilities. Every orientation
in the support is acyclic when the strict local growth condition holds.
No conditional independence or expected-cost estimate is used here.
-/

open Finset
namespace Graviterra.Delay

public theorem bipartite_threshold {I : Type*} [Fintype I] [DecidableEq I]
    (q A : I → I → ℕ) (p : I → I → ℝ)
    (symm : ∀ i j, q i j = q j i)
    (positive : ∀ i j, 0 < A i j)
    (hp : ∀ i j, 0 ≤ p i j) (opp : ∀ i j, p i j + p j i = 1)
    (growth : ∀ k i j, 0 < q k i → 0 < p k i → 1 - p i j < p k i → A k i < A i j)
    (c : I → Bool) (bip : ∀ i j, 0 < q i j → c i ≠ c j) :
    ∃ n : ℕ, ∃ m u : Fin n → ℝ, ∃ r : Fin n → I → ℕ,
      (∀ s, 0 < m s) ∧ (∑ s, m s = 1) ∧ (∀ s, 0 ≤ u s ∧ u s < 1) ∧
      (∀ s, Function.Injective (r s)) ∧
      (∀ s i j, 0 < q i j → (r s i < r s j ↔ if c j then u s < p i j else p j i ≤ u s)) ∧
      (∀ i j, 0 < q i j → (∑ s, m s * (if r s i < r s j then 1 else 0)) = p i j) := by
  let K := Option (I × I)
  let P : K → K → ℝ := fun a _ => a.elim 0 (fun e => p e.1 e.2)
  have rangeP : ∀ a b, 0 ≤ P a b ∧ P a b ≤ 1 := by
    rintro (_|⟨i,j⟩) b
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨hp i j,show p i j ≤ 1 by linarith [opp i j,hp j i]⟩
  obtain ⟨n,m,U,nm,one,unit,mean,_⟩ := threshold_law P rangeP
  let u := U none
  let M := m none
  have law (i j) : ∑ s, M s * (if u s < p i j then 1 else 0) = p i j :=
    mean (some (i,j)) none
  let E (s : Fin n) (i j : I) := if c j then u s < p i j else p j i ≤ u s
  have reverse (s i j) (h : 0 < q i j) : E s i j ↔ ¬E s j i := by
    have ne := bip _ _ h
    cases hi : c i <;> cases hj : c j <;> simp_all only [E,ite_false,
      ite_true,Bool.false_eq_true,not_lt,not_le,ne_eq,not_true_eq_false]
  classical
  have localThreshold (s : Fin n) (i : I) :
      ∃ t : ℝ, 0 ≤ t ∧ ∀ k, E s k i ↔ t < p k i := by
    cases hi : c i with
    | true => exact ⟨u s,(unit none s).1,fun k => by simp [E,hi]⟩
    | false =>
      let D := univ.filter (fun k => u s < p i k)
      rcases D.eq_empty_or_nonempty with emp|ne
      · refine ⟨0,le_rfl,fun k => ?_⟩
        have h : p i k ≤ u s := le_of_not_gt (fun bad =>
          (show k ∉ D by simp [emp]) (mem_filter.mpr ⟨mem_univ _,bad⟩))
        have pos : 0 < p k i := by
          have := (unit none s).2
          change u s < 1 at this
          linarith [opp i k]
        simp [E,hi,h,pos]
      obtain ⟨a,ha,mx⟩ := exists_max_image D (fun k => p k i) ne
      refine ⟨p a i,hp _ _,fun k => ?_⟩
      simp only [E,hi,Bool.false_eq_true,ite_false]
      constructor
      · intro h
        have x : u s < p i a := (mem_filter.mp ha).2
        linarith [opp i a,opp i k]
      · intro h
        exact le_of_not_gt (fun bad => h.not_ge (mx k (mem_filter.mpr ⟨mem_univ _,bad⟩)))
  choose t nt ht using localThreshold
  have order (s) := nested_order q A p (t s) (fun i j => 0 < q i j ∧ E s i j)
    positive opp growth (nt s) (fun i j h => ⟨h.1,(ht s j i).mp h.2,
      le_of_not_gt (fun bad => (reverse s i j h.1).mp h.2 ((ht s i j).mpr bad))⟩)
  choose r inj arrow using order
  have iffE (s i j) (h : 0 < q i j) : r s i < r s j ↔ E s i j := by
    refine ⟨fun lt => ?_,fun e => arrow s i j ⟨h,e⟩⟩
    by_contra bad
    exact lt.not_gt (arrow s j i ⟨by rwa [symm],of_not_not (mt (reverse s i j h).mpr bad)⟩)
  refine ⟨n,M,u,r,nm none,one none,unit none,inj,iffE,?_⟩
  intro i j h
  cases hj : c j with
  | true => simpa only [iffE _ _ _ h,E,hj,ite_true] using law i j
  | false =>
    have cmp (s) : M s * (if r s i < r s j then 1 else 0) =
        M s - M s * (if u s < p j i then 1 else 0) := by
      have a := iffE s i j h
      simp only [E,hj,Bool.false_eq_true,ite_false] at a
      by_cases hs : u s < p j i
      · simp [hs,mt a.mp hs.not_ge]
      · simp [hs,a.mpr (le_of_not_gt hs)]
    simp only [cmp,sum_sub_distrib,law,show ∑ s, M s = 1 from one none]
    linarith [opp i j]

end Graviterra.Delay

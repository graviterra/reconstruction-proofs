module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# A finite law for all threshold observations

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

All columns use the same partition of the unit interval. Include every
threshold along with zero and one. Each state sits at the left endpoint
of its interval and has probability equal to that interval's length.
Truncating every endpoint at a given threshold makes the probability
of its initial segment telescope.
-/

noncomputable section

open Finset
namespace Graviterra.Delay

private theorem endpoint_sum {n : ℕ} (f : Fin (n+1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib]
  linarith only [h]

private theorem initial_mass {n : ℕ} (t : Fin (n+1) ↪o ℝ) (h₀ : t 0 = 0)
    {x : ℝ} (hx : x ∈ Set.range t) :
    ∑ i : Fin n, (t i.succ - t i.castSucc) * (if t i.castSucc < x then 1 else 0) = x := by
  obtain ⟨j,rfl⟩ := hx
  have lower : t 0 ≤ t j := t.monotone (Fin.zero_le j)
  have upper : t j ≤ t (Fin.last n) := t.monotone (Fin.le_last j)
  calc
    _ = ∑ i : Fin n, (min (t i.succ) (t j) - min (t i.castSucc) (t j)) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : t i.castSucc < t j
      · have le : i.succ ≤ j := (show i.castSucc < j from t.lt_iff_lt.mp h)
        rw [ite_eq_left h, mul_one, min_eq_left (t.monotone le), min_eq_left h.le]
      · have le := le_of_not_gt h
        rw [ite_eq_right h, mul_zero, min_eq_right (le.trans (t.monotone Fin.castSucc_lt_succ.le)),
          min_eq_right le, sub_self]
    _ = t j := by
      refine (endpoint_sum (fun a => min (t a) (t j))).trans ?_
      rw [min_eq_right upper, min_eq_left lower, h₀, sub_zero]

/-- A finite positive-probability law matching every threshold and every
ordered difference of thresholds in the same column. -/
public theorem threshold_law {I : Type*} [Fintype I] (p : I → I → ℝ)
    (hp : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 1) :
    ∃ n : ℕ, ∃ m u : I → Fin n → ℝ, (∀ i s, 0 < m i s) ∧ (∀ i, ∑ s, m i s = 1) ∧
      (∀ i s, 0 ≤ u i s ∧ u i s < 1) ∧
      (∀ k i, ∑ s, m i s * (if u i s < p k i then 1 else 0) = p k i) ∧
      (∀ k i j, ∑ s, m i s * (if u i s < p k i then 1 else 0) *
        (if u i s < p j i then 0 else 1) = max 0 (p k i - p j i)) := by
  classical
  let A := insert (0 : ℝ) (insert 1 (univ.image (fun z : I × I => p z.1 z.2)))
  have a₀ : 0 ∈ A := mem_insert_self _ _
  have a₁ : 1 ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have bounds (x : ℝ) (h : x ∈ A) : 0 ≤ x ∧ x ≤ 1 := by
    rcases mem_insert.mp h with rfl|h
    · exact ⟨le_rfl,zero_le_one⟩
    rcases mem_insert.mp h with rfl|h
    · exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact hp _ _
  let n := A.card - 1
  have card : A.card = n+1 := (Nat.sub_add_cancel (card_pos.mpr ⟨_,a₀⟩)).symm
  let t := A.orderEmbOfFin card
  have covers (x : ℝ) (h : x ∈ A) : x ∈ Set.range t := by
    rw [show Set.range t = (A : Set ℝ) from A.range_orderEmbOfFin card]
    exact h
  have h₀ : t 0 = 0 := by
    obtain ⟨j,h⟩ := covers _ a₀
    exact le_antisymm ((t.monotone (Fin.zero_le j)).trans_eq h)
      (bounds _ (A.orderEmbOfFin_mem card 0)).1
  have h₁ : t (Fin.last n) = 1 := by
    obtain ⟨j,h⟩ := covers _ a₁
    exact le_antisymm (bounds _ (A.orderEmbOfFin_mem card _)).2
      (h ▸ t.monotone (Fin.le_last j))
  let m (s : Fin n) := t s.succ - t s.castSucc
  let u (s : Fin n) := t s.castSucc
  have hit (k i : I) : ∑ s, m s * (if u s < p k i then 1 else 0) = p k i :=
    initial_mass t h₀ (covers _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_image.mpr ⟨(k,i),mem_univ _,rfl⟩))))
  refine ⟨n,fun _ => m,fun _ => u,fun _ s => sub_pos.mpr (t.strictMono Fin.castSucc_lt_succ),
    fun _ => (endpoint_sum t).trans (by rw [h₀,h₁,sub_zero]),?_,hit,?_⟩
  · intro _ s
    exact ⟨(bounds _ (A.orderEmbOfFin_mem card s.castSucc)).1,
      (t.strictMono (Fin.castSucc_lt_last s)).trans_eq h₁⟩
  intro k i j
  rcases le_total (p j i) (p k i) with h|h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    refine Eq.trans ?_ (congrArg₂ (· - ·) (hit k i) (hit j i))
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : u s < p j i
    · simp [hs, hs.trans_le h]
    simp [hs]
  rw [max_eq_left (sub_nonpos.mpr h)]
  refine sum_eq_zero fun s _ => ?_
  by_cases hs : u s < p k i
  · simp [hs, hs.trans_le h]
  simp [hs]

#print axioms threshold_law

end Graviterra.Delay
end

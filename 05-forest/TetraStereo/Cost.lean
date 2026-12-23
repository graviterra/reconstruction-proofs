module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import TetraStereo.Replication.Graph

/-! Graviterra · Bipartite extremizers. Two-level order adapted from DelayBasic.lean. -/

noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical

universe u v
variable {I : Type u} [Fintype I]
private theorem one_edge_count (G : Graph I) (f : I → ℕ) (hf : Function.Injective f) :
    2 * (∑ i, ∑ j, if f j < f i then G.q i j else 0) = ∑ i, ∑ j, G.q i j := by
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (f j) (f i) with h|h|h
  · simp [h,not_lt.mpr h.le]
  · obtain rfl := hf h
    simp [G.diag]
  · simp [h,not_lt.mpr h.le,G.symm j i]

/-- An explicit two-level order attains the lower bound on bipartite graphs. -/
theorem bipartite_paths (G : Graph I) (b : I → Bool)
    (hb : ∀ i j, b i = b j → G.q i j = 0) :
    ∃ f : I → ℕ, Function.Injective f ∧
      2 * (∑ i, paths G f i) = 2 * Fintype.card I + ∑ i, ∑ j, G.q i j := by
  let e := Fintype.equivFin I
  let f := fun i => if b i then Fintype.card I + (e i).val else (e i).val
  have hf : Function.Injective f := by
    intro i j h
    apply e.injective
    apply Fin.ext
    have hi := (e i).isLt
    have hj := (e j).isLt
    unfold f at h
    split_ifs at h <;> omega
  have earlier {i j : I} (h : f j < f i) (hne : G.q i j ≠ 0) :
      b j = false ∧ b i = true := by
    have ne : b i ≠ b j := fun t => hne (hb i j t)
    have hi := (e i).isLt
    cases hu : b i <;> cases hv : b j <;> simp [hu,hv,f] at h ne ⊢
    omega
  have source (i : I) (hi : b i = false) : paths G f i = 1 := by
    rw [paths.eq_1,add_eq_left]
    apply sum_eq_zero
    intro j _
    split
    · rename_i h
      have z : G.q i j = 0 := by
        by_contra hn
        have := (earlier h hn).2
        simp [hi] at this
      rw [z,zero_mul]
    · rfl
  have count (i : I) : paths G f i = 1 + ∑ j, if f j < f i then G.q i j else 0 := by
    rw [paths.eq_1]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases h : f j < f i
    · by_cases hn : G.q i j = 0
      · simp [h,hn]
      · simp [h,source j (earlier h hn).1]
    · simp [h]
  refine ⟨f,hf,?_⟩
  simp only [count,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    Nat.mul_add,one_edge_count G f hf]

end Replication.GraphMargin
end

namespace Graviterra.Delay
open Finset Replication.GraphMargin

public theorem bipartite_exact {I J : Type*} [Fintype I] [Fintype J]
    (q : I → I → ℕ) (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0) :
    let B := 2 * Fintype.card I + ∑ i, ∑ j, q i j
    let bip := ∃ c : I → Bool, ∀ i j, c i = c j → q i j = 0
    (∀ g : I → J → ℝ, (∀ i j, g i j ≤ 1) →
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) →
      (∀ i k, i ≠ k → ∀ v : J → ℕ, (∑ j, v j) ≤ q i k + 1 →
        (∑ j, g i j * (v j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℝ)) ≤ 0) →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j:ℝ)) →
        B ≤ 2 * ∑ j, w j ∧ (B = 2 * ∑ j, w j → bip)) ∧
    (bip → ∃ g : I → I → ℝ, ∃ w : I → ℕ, (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ v : I → ℕ, (∑ j, v j) ≤ q i k + 1 →
        (∑ j, g i j * (v j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℝ)) ≤ 0) ∧
      (∀ i, ∑ j, g i j * (w j:ℝ) = 1) ∧ 2 * (∑ j, w j) = B) := by
  classical
  intro B bip
  let G : Graph I := ⟨q,symm,diag⟩
  constructor
  · intro g cap single block w win
    have hg : Legal G g := ⟨cap,single,block⟩
    constructor
    · have hp : CutPrices G G (fun _ _ => 0) :=
        ⟨fun _ _ a => a, fun _ _ => rfl,fun _ _ z => (lt_irrefl _ z).elim,
          fun _ _ _ _ _ _ => Nat.zero_le _⟩
      obtain ⟨c,b⟩ := delay_cut_bound G G _ hp g hg w win
      simpa [B,G] using b
    intro eq
    by_contra bad
    have z := delay_turn_bound G G (fun _ _ h => h) bad 1
      (fun _ _ _ _ a b => Nat.mul_pos a b) g hg w win
    change B + 2 * 1 ≤ 2 * ∑ j, w j at z
    omega
  · rintro ⟨c,hc⟩
    obtain ⟨f,hf,eq⟩ := bipartite_paths G c hc
    have leg := legal_gains (order_form G f hf)
    exact ⟨_,_,leg.cap,leg.single,leg.block,unit_totals G f,eq⟩

end Graviterra.Delay

module
public import TetraStereo.Prefix
public import TetraStereo.Limited
import Mathlib.Tactic.Linarith

/-!
# Graviterra · Prefix thresholds when each position is tested at most once
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A threshold-minimizing family trims the experiment to a set of positions.
The only pricing input used below is the estimate on its indicator vector.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]

theorem once_budget_exists {G : Graph I} {g : I → J → ℝ} {r : I → ℕ} (leg : Once G g)
    (wins : ∀ i, (r i:ℝ) < ∑ j, g i j) :
    ∃ F : I → Finset I → ℕ,
      (∀ S, Budget g r S (fun i => F i S)) ∧ (∀ i S, 1 + r i ≤ F i S) ∧
      (∀ i, Monotone (F i)) ∧ (∀ i, F i univ ≤ (P g i).card) := by
  obtain ⟨F,hF,base,mono,_,_,cap,_⟩ :=
    threshold_prefix G.q r g leg.cap leg.single (once_block G g leg) wins
  exact ⟨F,fun S i => hF i S,base,mono,cap⟩

omit [Fintype I] in
theorem once_debit_nonneg {G : Graph I} {g : I → J → ℝ} (leg : Once G g) (i k) :
    0 ≤ debit g i k := by
  unfold debit
  split
  · exact le_rfl
  · rename_i h
    exact neg_nonneg.mpr (sum_nonpos fun j hj => le_of_not_gt fun t =>
      h (leg.single _ _ j t (mem_filter.mp hj).2))

omit [Fintype I] in
theorem once_debit_trim {G : Graph I} {g : I → J → ℝ} (leg : Once G g) {i k}
    (ne : i ≠ k) {U : Finset J} (sub : U ⊆ P g k) :
    -(∑ j ∈ U, g i j) ≤ debit g i k := by
  have hn : (∑ j ∈ P g k \ U, g i j) ≤ 0 :=
    sum_nonpos fun j hj => le_of_not_gt fun t =>
      ne (leg.single _ _ j t (mem_filter.mp (mem_sdiff.mp hj).1).2)
  rw [debit,ite_eq_right ne,neg_le_neg_iff]
  linarith [sum_sdiff (f := g i) sub]

theorem once_trim_hits {G : Graph I} {g : I → J → ℝ} {r : I → ℕ}
    {t : I → ℕ} (leg : Once G g) (h : Budget g r univ t) :
    ∃ W : Finset J, (∀ i, (r i:ℝ) < ∑ j ∈ W, g i j) ∧
      ∀ i, (W.filter fun j => 0 < g i j).card = t i := by
  choose U sub count gain using fun i => (h i).1
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint U := by
    intro i _ k _ ne
    exact disjoint_left.mpr fun j hi hk =>
      ne (leg.single i k j (mem_filter.mp (sub i hi)).2 (mem_filter.mp (sub k hk)).2)
  refine ⟨univ.biUnion U,?_,?_⟩
  · intro i
    rw [sum_biUnion dis,←add_sum_erase _ _ (mem_univ i)]
    have b : ∑ k ∈ univ.erase i, -(∑ j ∈ U k, g i j) ≤ ∑ k, debit g i k :=
      (sum_le_sum fun k hk => once_debit_trim leg (mem_erase.mp hk).1.symm (sub k)).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset i _) fun k _ _ => once_debit_nonneg leg _ _)
    rw [sum_neg_distrib] at b
    have z := gain i
    unfold D at z
    linarith
  · intro i
    rw [← count i]
    congr 1
    ext j
    rw [mem_filter]
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp h1
      exact (leg.single i k j h2 (mem_filter.mp (sub k hk)).2).symm ▸ hk
    · intro hj
      exact ⟨mem_biUnion.mpr ⟨i,mem_univ _,hj⟩,(mem_filter.mp (sub i hj)).2⟩

/-- The pricing interface only uses this graph, demand and column type. -/
def OncePrices (G : Graph I) (r : I → ℕ) (J : Type v) [Fintype J] : Prop :=
  ∀ (c : I → ℕ) (g : I → J → ℝ) (w : J → ℕ), Limited G g w →
    (∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * hits g w i

/-- A separating price for the requested vector of hit counts would
contradict pricing on the indicator word. Every coordinate is at most one. -/
theorem once_hit_law (G : Graph I) (g : I → J → ℝ) (r : I → ℕ)
    (prices : OncePrices G r J) (leg : Once G g) (W : Finset J)
    (win : ∀ i, (r i : ℝ) < ∑ j ∈ W, g i j) :
    Law G r (fun i => ((W.filter fun j => 0 < g i j).card : ℝ)) := by
  by_contra bad
  obtain ⟨c,sep⟩ := separator (fun _ => Nat.cast_nonneg _) bad
  let w : J → ℕ := fun j => if j ∈ W then 1 else 0
  have sub : w ≤ (fun _ => 1 : J → ℕ) := by
    intro j
    change w j ≤ 1
    unfold w
    split <;> omega
  have hw (i) : (r i:ℝ) < ∑ j, g i j * (w j:ℝ) := by
    simpa [w,←sum_filter] using win i
  obtain ⟨f,hf,le⟩ := prices c g w (Limited.mono leg sub) hw
  have hit (i) : hits g w i = (W.filter fun j => 0 < g i j).card := by
    rw [hits,card_eq_sum_ones,sum_filter,←show univ.filter (fun j => j ∈ W) = W by ext; simp,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : 0 < g i j <;> simp [w,h]
  simp only [hit] at le
  exact (sep f hf).not_ge (by exact_mod_cast le)

theorem once_prefix_law (G : Graph I) (g : I → J → ℝ) (r : I → ℕ)
    (prices : OncePrices G r J) (leg : Once G g) {t : I → ℕ} (ht : Budget g r univ t) :
    Law G r (fun i => t i) := by
  obtain ⟨W,win,eq⟩ := once_trim_hits leg ht
  simpa only [eq] using once_hit_law G g r prices leg W win

end Graviterra.Delay.Prefix

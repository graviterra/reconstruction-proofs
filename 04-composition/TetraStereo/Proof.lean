module

public import TetraStereo.Classification
public import TetraStereo.Capacity
public import TetraStereo.Sharp
public import TetraStereo.Panels
public import TetraStereo.Replication.Geometry
@[expose] public section
open Finset
open Replication.FiniteBudget
noncomputable section

namespace Graviterra.Panels

/-- A minimal set of blockers consumes a distinct parity per blocker and
an additional dimension for each independent first win. -/
theorem rank_budget {I J : Type*} [Fintype I] [Fintype J]
    (v : I → J → ℝ) (N : ℕ) :
    let cost (w : J → ℕ) := ∑ j, w j
    let gain (i : I) (w : J → ℕ) := ∑ j, (w j : ℝ) * v i j
    let next : Set (J → ℝ) :=
      {x | ∃ w : J → ℕ, cost w = N+1 ∧ (∀ i, 0 < gain i w) ∧
        x = fun j => (w j : ℝ)}
    (∀ w : J → ℕ, 0 < cost w → cost w ≤ N → ¬ ∀ i, 0 < gain i w) →
    (∀ i, ∃ w : J → ℕ, 0 < cost w ∧ cost w ≤ N ∧ ∀ k, k ≠ i → 0 < gain k w) →
    (Fintype.card I ≤ ∑ k ∈ range (min N (Fintype.card J)), Nat.choose (Fintype.card J) (k+1)) ∧
    (Fintype.card I + Module.finrank ℝ (Submodule.span ℝ next) ≤ 2 ^ Fintype.card J - 1) ∧
    (Nontrivial I → Fintype.card I + 1 ≤ 2 ^ Fintype.card J - 1) := by
  intro size gain next hide drop
  have mh : Replication.FiniteBudget.Minimal (avg (N := N) v) := by
    constructor
    · intro w win
      apply hide w.val w.property.1 w.property.2
      intro i
      exact (div_pos_iff_of_pos_right (show (0 : ℝ) < (cost w.val : ℝ) by
        exact_mod_cast w.property.1)).mp (win i)
    · intro i
      obtain ⟨w,hp,hc,win⟩ := drop i
      refine ⟨⟨w,hp,hc⟩, fun k hk => div_pos (win k hk) ?_⟩
      exact_mod_cast hp
  have sub : Submodule.span ℝ next ≤
      Submodule.span ℝ (Set.range fun w : ↥(wins v (N+1)) => vec w.val) := by
    apply Submodule.span_le.mpr
    rintro x ⟨w,eq,win,rfl⟩
    have pos : 0 < cost w := by change 0 < size w; rw [eq]; omega
    let z : Word J (N+1) := ⟨w,pos,eq.le⟩
    have hz : z ∈ wins v (N+1) := mem_wins.mpr fun i =>
      div_pos (win i) (by exact_mod_cast pos)
    exact Submodule.subset_span ⟨⟨z,hz⟩,rfl⟩
  refine ⟨budget_helly mh, ?_, fun _ => strict_parity mh⟩
  exact (Nat.add_le_add_left (Submodule.finrank_mono sub) _).trans (first_rank mh)

/-- Fourteen essential rivals with strictly positive witnesses. Uniqueness
and the no-ties conclusion hold for every signed integer vector with
coordinate sum in (0,T], hence also for nonnegative counts in that range. -/
theorem fourteen_rivals (a b c : ℕ) :
    let T : ℤ := 30 + 11 * (a : ℤ) + 7 * b + 3 * c
    let cost (x : Fin 4 → ℤ) := ∑ j, x j
    let value (r x : Fin 4 → ℤ) := ∑ j, r j * x j
    ∃ (G : Fin 14 → Fin 4 → ℤ) (W : Fin 4 → ℤ) (V : Fin 14 → Fin 4 → ℤ),
    (∀ j, 0 < W j) ∧ cost W = T ∧ (∀ i, 0 < value (G i) W) ∧
    (∀ i, (∀ j, 0 < V i j) ∧ 0 < cost (V i) ∧ cost (V i) < T ∧
      value (G i) (V i) < 0 ∧ ∀ j, j ≠ i → 0 < value (G j) (V i)) ∧
    (∀ x, 0 < cost x → cost x ≤ T →
      (∀ i, value (G i) x ≠ 0) ∧ Function.Injective (fun i => value (G i) x) ∧
      ((∀ i, 0 ≤ value (G i) x) → x = W)) := by
  intro T size value
  have hsize (x : Fin 4 → ℤ) : size x = Replication.Fourteen.len x := by
    rw [Replication.Fourteen.length4]
    simp [size, Fin.sum_univ_succ, add_assoc]
  have hs : size = Replication.Fourteen.len := funext hsize
  rw [hs]
  exact ⟨_,_,_,Replication.Fourteen.fourteen a b c⟩

end Graviterra.Panels

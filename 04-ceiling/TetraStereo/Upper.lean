module
public import TetraStereo.Replication.Geometry

@[expose] public section
/-!
# Graviterra · Upper bound for arbitrary real gains
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ceiling
open Finset
open Replication.FiniteBudget
set_option maxHeartbeats 900000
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


end Graviterra.Ceiling

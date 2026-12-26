module
public import TetraStereo.GameExtract
public import TetraStereo.GameQuadratic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sequences

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable {G : Game I J} {α : ℝ}

def continuations (G : Game I J) := {z : I × J // G.loop z.1 z.2}
instance (G : Game I J) : Fintype G.continuations :=
  inferInstanceAs (Fintype {z : I × J // G.loop z.1 z.2})

theorem LowerBounds (ha : Irrational α) (H : G.Limit α) :
    IsAlgebraic ℚ α ∧ max 3 (minpoly ℚ α).natDegree ≤ min (Fintype.card I) (Fintype.card J) ∧
    (minpoly ℚ α).natDegree ≤ Fintype.card G.continuations + 1 := by
  obtain ⟨p,q,hi,hj,h⟩ := extract ha.ne_zero H
  have h' := lower ha h
  refine ⟨(equalizers_degree _ h).1, h'.trans (min_le_min
    (Fintype.card_le_of_injective _ (Subtype.val_injective (p := p)))
    (Fintype.card_le_of_injective _ (Subtype.val_injective (p := q)))), ?_⟩
  let f (z : (G.restrict p q).live) : G.continuations :=
    ⟨(z.val.val,z.property.choose.val),z.property.choose_spec⟩
  have hf : Function.Injective f := fun _ _ he => Subtype.ext
    (Subtype.ext (congrArg (fun z : G.continuations => z.val.1) he))
  exact (live_bound h).trans (Nat.succ_le_succ (Fintype.card_le_of_injective f hf))

theorem algebraic_limit (H : G.Limit α) : IsAlgebraic ℚ α := by
  by_cases h : α = 0
  · rw [h];exact isAlgebraic_zero
  obtain ⟨_,_,_,_,hc⟩ := extract h H
  exact (equalizers_degree _ hc).1

theorem minimal_count {n : ℕ} (B : Construction.Mat n ℚ) :
    Fintype.card (minimal B).continuations = n := by
  let f : Fin n → (minimal B).continuations := fun i => ⟨(i.succ,i.succ),rfl,i.succ_ne_zero⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j e
      exact Fin.succ_injective _ (congrArg (fun z : (minimal B).continuations => z.val.1) e)
    · rintro ⟨⟨i,j⟩,hij⟩
      change i = j ∧ j ≠ 0 at hij
      obtain ⟨rfl,h⟩ := hij
      exact ⟨i.pred h,Subtype.ext (by simp [f])⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin _)

theorem single_count (a r K d : ℚ) :
    Fintype.card (singleLoop a r K d).continuations = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨(2,2),rfl,rfl⟩,?_⟩
  rintro ⟨⟨i,j⟩,h⟩
  change i=2 ∧ j=2 at h
  exact Subtype.ext (Prod.ext h.1 h.2)

/-- Both size bounds are attained by one game. -/
theorem both_minima (ha : Irrational α) (h : IsAlgebraic ℚ α) :
    ∃ (n : ℕ) (G : Game (Fin n) (Fin n)),
      n = max 3 (minpoly ℚ α).natDegree ∧
      Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree ∧
      G.Equalizers α ∧ G.StrongValue α := by
  have hd := (minpoly.two_le_natDegree_iff h.isIntegral).mpr ha
  by_cases he : (minpoly ℚ α).natDegree = 2
  · obtain ⟨a,r,K,d,h₁,h₂,_⟩ := quadratic_game ha h he (show (0:ℝ) < 1 by norm_num)
    exact ⟨3,singleLoop a r K d,by omega,by rw [single_count,he],h₁,h₂⟩
  let n := (minpoly ℚ α).natDegree - 1
  have hn : max 3 (minpoly ℚ α).natDegree = n+1 := by dsimp [n];omega
  obtain ⟨B,h₁,h₂,_⟩ := minimal_game ha h (show (0:ℝ) < 1/2 by norm_num) (by norm_num) hn
  exact ⟨n+1,minimal B,hn.symm,by rw [minimal_count];omega,h₁,h₂⟩
end Game
end Graviterra.Absorption


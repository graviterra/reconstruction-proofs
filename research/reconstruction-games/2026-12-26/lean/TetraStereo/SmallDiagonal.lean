module
public import TetraStereo.SmallLift
public import TetraStereo.SmallCycle

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
namespace Graviterra.Absorption.Small
open Game

/-- SMALL, Theorem 1. Exact diagonal mask and value guarantees.
The arithmetic size of the table is a separate question. -/
theorem diagonal_game (α : ℝ) (ha : Irrational α) (h : IsAlgebraic ℚ α) :
    ∃ (m : ℕ) (G : Game (Fin (m+1)) (Fin (m+1))),
      m = (minpoly ℚ α).natDegree ∧ G.loop = Eq ∧
      Fintype.card G.continuations = m + 1 ∧ G.Equalizers α ∧ G.StrongValue α ∧
      G.Uniform α ∧ G.Discounted α ∧ G.Limit α := by
  suffices ∃ (m : ℕ) (G : Game (Fin (m+1)) (Fin (m+1))),
      m = (minpoly ℚ α).natDegree ∧ G.loop = Eq ∧ G.Equalizers α by
    obtain ⟨m,G,hd,hl,he⟩ := this
    have hs := strong he
    refine ⟨m,G,hd,hl,?_,he,hs,hs.uniform,hs.discounted,has_limit hs⟩
    let f : Fin (m+1) → G.continuations := fun i => ⟨(i,i),by rw [hl]⟩
    have hf : Function.Bijective f := by
      refine ⟨fun i j e => congrArg (fun z : G.continuations => z.val.1) e,?_⟩
      rintro ⟨⟨i,j⟩,hij⟩
      rw [hl] at hij
      exact ⟨i,Subtype.ext (Prod.ext rfl hij)⟩
    exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin _)
  have hd := (minpoly.two_le_natDegree_iff h.isIntegral).mpr ha
  by_cases e : (minpoly ℚ α).natDegree = 2
  · obtain ⟨G,hl,he⟩ := quadratic ha h e
    exact ⟨2,G,e.symm,hl,he⟩
  let n := (minpoly ℚ α).natDegree - 1
  have hn : max 3 (minpoly ℚ α).natDegree = n+1 := by dsimp [n];omega
  obtain ⟨B,he,_⟩ := minimal_game ha h (show (0:ℝ) < 1/2 by norm_num) (by norm_num) hn
  exact ⟨n+1,splitTable B,by omega,rfl,split_equal B he⟩

end Graviterra.Absorption.Small

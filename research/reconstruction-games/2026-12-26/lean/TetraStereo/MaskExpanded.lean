module
public import TetraStereo.MaskPadding

@[expose] public noncomputable section
/-! Graviterra · The fixed exceptional mask works throughout the padded range. -/
open Finset Matrix Filter Topology Graviterra.Construction
open scoped Classical
namespace Graviterra.Absorption.MaskPrice
open Game
variable {α : ℝ} {n : ℕ}

/-- A single mask at every size d ≥ max(4,deg α), with exactly d continuing
pairs, uniformly bounded rational rewards and arbitrarily fast absorption. -/
theorem padded_upper (ha : Irrational α) (halg : IsAlgebraic ℚ α) (hn : n ≠ 0)
    (hd : (minpoly ℚ α).natDegree ≤ n+1+1+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η →
      ∃ G : Game (Fin (n+1+1+1)) (Fin (n+1+1+1)), Stationary G α η ∧
      height G α ≤ C ∧ G.StrongValue α ∧ Fintype.card G.continuations = n+1+1+1 ∧
      ∀ i j, G.loop i j ↔ (i=j ∧ j ≠ 0) ∨ (i=(penult n).succ ∧ j=(Fin.last _).succ) := by
  obtain ⟨p,hp,deg,hs,root,avoid⟩ := pad_shift ha halg (show 2 ≤ n+1+1 by omega) _ hd
  obtain ⟨a,σ,hin,ha₀,heval,ht,hconj⟩ := root_data α ha p hp deg hs root
  let δ := fun i : Fin (n+1+1) => a i.succ - (α:ℂ)
  let b := fun i : Fin (n+1+1+1) => -p.coeff i.val
  obtain ⟨A,hA,h⟩ := extra_bounded hn α a b hin ha₀
    (fun j => root_recurrence p hp deg (a j) (heval j))
    (shiftCoeffs δ) (by rw [shift_trace];exact ht)
    (padded_trace hp hs deg avoid a hin ha₀ heval)
    (shift_power δ σ hconj)
  refine ⟨A,hA,fun η he => ?_⟩
  obtain ⟨B,x,y,hb,hx,hy,hr,hl,hh⟩ := h η he
  have hq : Construction.Binary (pattern n ℚ) := extra_binary
  have hz (i) : pattern n ℚ i 0 ≠ 0 := by simp [pattern_zero]
  have h0 (j) : pattern n ℚ 0 j ≠ 0 := by
    rintro e
    rcases (pattern_zero _ _).mp e with ⟨e,ne⟩|⟨e,_⟩
    · exact ne e.symm
    · exact (Fin.succ_ne_zero _) e.symm
  have hw : Continuation (pattern n ℚ) x η :=
    one_more_rapid (penult n) (fun _ _ z => ((pattern_zero _ _).mp z).imp id And.left) he hx
  have hv : Continuation (pattern n ℚ)ᵀ y η :=
    one_more_rapid (Fin.last _) (by
      intro i j z
      rcases (pattern_zero j i).mp z with ⟨rfl,hi⟩ | ⟨_,hi⟩
      · exact Or.inl ⟨rfl,hi⟩
      · exact Or.inr hi) he hy
  have st := table_stationary hq hb hz h0 hx.1 hy.1 hw hv
    (by rwa [pattern_cast]) (by rwa [pattern_cast])
  have ge : (table (pattern n ℚ) B).Equalizers α := by
    obtain ⟨_,_,a,b,_⟩ := st
    exact ⟨_,_,a,b⟩
  refine ⟨table (pattern n ℚ) B,st,height_le fun i j => ?_,strong ge,
    pattern_count ?_,pattern_zero⟩
  · rw [table_gap hq hb,pattern_cast]
    exact (hh i j).le
  · exact pattern_zero

end Graviterra.Absorption.MaskPrice

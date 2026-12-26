module
public import TetraStereo.MaskBridge

@[expose] public section
/-! Graviterra · Price certificates from normalized matrix laws. -/
noncomputable section
namespace Graviterra.Absorption.MaskPrice
open Finset Matrix Filter Topology Graviterra.Construction Game
open scoped Classical
variable {n : ℕ} {α η ρ : ℝ}


def table (Q B : Mat n ℚ) : Game (Fin (n+1)) (Fin (n+1)) where
  loop i j := Q i j = 0
  reward i j := B i j

variable {Q B : Mat n ℚ} {x y : Vec n ℝ}

theorem table_gap (hq : Construction.Binary Q) (hb : Legal Q B) (i j) :
    (table Q B).gap α i j = Construction.cast B i j - α * Construction.cast Q i j := by
  rcases hq i j with h|h
  · simp [Game.gap,table,h,hb _ _ h,Construction.cast]
  · simp [Game.gap,table,h,Construction.cast]

theorem wait_bound (Q : Mat n ℚ) (hx : ∀ i, 0 < x i) (hw : Continuation Q x η) (j) :
    (∑ i, (Game.normalize x hx).p i * if Q i j = 0 then 1 else 0) ≤ η := by
  have hp : 0 < ∑ i, x i := sum_pos (fun i _ => hx i) univ_nonempty
  have e := (div_le_iff₀ hp).mpr (hw j).le
  simpa [Game.normalize,mul_ite,sum_div,ite_div] using e

theorem table_stationary (hq : Construction.Binary Q) (hb : Legal Q B)
    (hq0 : ∀ i, Q i 0 ≠ 0) (h0q : ∀ j, Q 0 j ≠ 0)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hw : Continuation Q x η) (hv : Continuation Qᵀ y η)
    (hr : Construction.cast B *ᵥ y = α • (Construction.cast Q *ᵥ y))
    (hl : x ᵥ* Construction.cast B = α • (x ᵥ* Construction.cast Q)) :
    Stationary (table Q B) α η := by
  have rx : (table Q B).rowEqual x α := by
    refine ⟨hx,fun j => ⟨0,h0q j⟩,fun j => ?_⟩
    have hh := congrFun hl j
    change (∑ i, x i * Construction.cast B i j) = α * ∑ i, x i * Construction.cast Q i j at hh
    rw [← sub_eq_zero.mpr hh,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [table_gap hq hb];ring
  have cy : (table Q B).colEqual y α := by
    refine ⟨hy,fun i => ⟨0,hq0 i⟩,fun i => ?_⟩
    have hh := congrFun hr i
    change (∑ j, Construction.cast B i j * y j) = α * ∑ j, Construction.cast Q i j * y j at hh
    rw [← sub_eq_zero.mpr hh,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [table_gap hq hb];ring
  refine ⟨x,y,rx,cy,fun j => le_trans ?_ (wait_bound Q hx hw j),
    fun i => le_trans ?_ (wait_bound Qᵀ hy hv i)⟩
  · apply sum_le_sum
    intro i _
    by_cases e : Q i j = 0 <;> simp [waiting,table,e]
  · apply sum_le_sum
    intro j _
    by_cases e : Q i j = 0 <;> simp [waiting,table,e]

theorem normal_wait (hη : 0 < η) (hx : Eligible x η) :
    Continuation (mask n ℚ) x η ∧ Continuation (mask n ℚ)ᵀ x η := by
  have h1 : Continuation (mask n ℚ) x η := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · have hp : 0 < ∑ i, x i := sum_pos (fun i _ => hx.1 i) univ_nonempty
      simpa [mask] using mul_pos hη hp
    · simpa [mask] using hx.2 i
  have h2 : (mask n ℚ)ᵀ = mask n ℚ := by
    ext i j
    by_cases e : i=j
    · rw [e];rfl
    · simp [mask,e,Ne.symm e]
  exact ⟨h1,h2.symm ▸ h1⟩

end Graviterra.Absorption.MaskPrice

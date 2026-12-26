module
public import TetraStereo.GameControl

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

/-- Equal bits absorb. Equal coarse indices also absorb, for either bit. -/
def doubled (B : Matrix I I ℚ) : Game (I × Bool) (I × Bool) where
  loop i j := i.1 ≠ j.1 ∧ i.2 ≠ j.2
  reward i j := if i.1 = j.1 then B i.1 j.1 / 2 else B i.1 j.1

variable [DecidableEq I] {α : ℝ}

private theorem block_column (B : Matrix I I ℚ) (α z : ℝ) (i j : I) (k : Bool) :
    (∑ b : Bool, z * (doubled B).gap α (i,b) (j,k)) =
      z * liftQ B i j - α * (z * liftQ (total I) i j) := by
  by_cases h : i = j <;> cases k <;>
    simp [Game.gap,doubled,total,h] <;> ring

private theorem block_row (B : Matrix I I ℚ) (α z : ℝ) (i j : I) (k : Bool) :
    (∑ b : Bool, z * (doubled B).gap α (i,k) (j,b)) =
      liftQ B i j * z - α * (liftQ (total I) i j * z) := by
  by_cases h : i = j <;> cases k <;>
    simp [Game.gap,doubled,total,h] <;> ring

theorem doubled_equalizers (B : Matrix I I ℚ) (x y : I → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hr : liftQ B *ᵥ y = α • (liftQ (total I) *ᵥ y))
    (hl : x ᵥ* liftQ B = α • (x ᵥ* liftQ (total I))) :
    (doubled B).Equalizers α := by
  refine ⟨fun i => x i.1, fun j => y j.1, ⟨fun i => hx i.1,fun j => ⟨j,by simp [doubled]⟩,?_⟩,
    ⟨fun j => hy j.1,fun i => ⟨i,by simp [doubled]⟩,?_⟩⟩
  · rintro ⟨j,k⟩
    rw [Fintype.sum_prod_type]
    simp only [block_column]
    simp only [sum_sub_distrib,← mul_sum]
    exact sub_eq_zero.mpr (congrFun hl j)
  · rintro ⟨i,k⟩
    rw [Fintype.sum_prod_type]
    simp only [block_row]
    simp only [sum_sub_distrib,← mul_sum]
    exact sub_eq_zero.mpr (congrFun hr i)

/-- SMALL §1. The action count is exactly twice the algebraic degree. -/
theorem algebraic_deterministic (α : ℝ) (h : IsAlgebraic ℚ α) :
    ∃ d : ℕ, d = (minpoly ℚ α).natDegree ∧ 0 < d ∧
      ∃ B : Matrix (Fin d) (Fin d) ℚ, (doubled B).Equalizers α ∧ (doubled B).Forces α := by
  obtain ⟨d,hd,hp,T,v,w,hv,hw,he,hs⟩ := algebraic_model α h
  let : Nonempty (Fin d) := ⟨⟨0,hp⟩⟩
  obtain ⟨B,x,y,hx,hy,hr,hl⟩ := balance α T v w hv hw he hs
  have hB := doubled_equalizers B x y hx hy hr hl
  exact ⟨d,hd,hp,B,hB,Game.equalizers_force hB⟩

end Graviterra.Absorption


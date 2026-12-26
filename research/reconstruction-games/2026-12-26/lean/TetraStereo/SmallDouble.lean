module
public import TetraStereo.GameUniform

@[expose] public section
/-!
# Graviterra · Doubling an algebraic pencil

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each pair of distinct indices has one absorbing bit for each opposing bit.
At equal indices both bits absorb. This deterministically realizes the
matrix `I + J` after summing over one bit.
-/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Game
variable {n : ℕ} {α : ℝ}

def doubled (B : Matrix (Fin n) (Fin n) ℚ) : Game (Fin n × Bool) (Fin n × Bool) where
  loop i j := i.1 ≠ j.1 ∧ i.2 ≠ j.2
  reward i j := if i.1 = j.1 then B i.1 j.1 / 2 else B i.1 j.1

theorem bit_row (B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (b : Bool) :
    ∑ a, (doubled B).gap α (i,a) (j,b) =
      liftQ B i j - α * liftQ (total (Fin n)) i j := by
  by_cases h : i = j <;> cases b <;>
    simp [doubled,gap,total,h] <;> ring

theorem bit_col (B : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) (a : Bool) :
    ∑ b, (doubled B).gap α (i,a) (j,b) =
      liftQ B i j - α * liftQ (total (Fin n)) i j := by
  by_cases h : i = j <;> cases a <;>
    simp [doubled,gap,total,h] <;> ring

theorem doubled_equal (B : Matrix (Fin n) (Fin n) ℚ) (x y : Fin n → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hr : liftQ B *ᵥ y = α • (liftQ (total (Fin n)) *ᵥ y))
    (hl : x ᵥ* liftQ B = α • (x ᵥ* liftQ (total (Fin n)))) :
    (doubled B).Equalizers α := by
  refine ⟨fun i => x i.1,fun j => y j.1,⟨fun i => hx _,fun j =>
    ⟨j,by simp [doubled]⟩,?_⟩,⟨fun j => hy _,fun i => ⟨i,by simp [doubled]⟩,?_⟩⟩
  · rintro ⟨j,b⟩
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,bit_row,mul_sub,sum_sub_distrib,mul_left_comm (x _) α,← mul_sum]
    exact sub_eq_zero.mpr (congrFun hl j)
  · rintro ⟨i,a⟩
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,bit_col,mul_comm (y _),sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    exact sub_eq_zero.mpr (congrFun hr i)

theorem twice_degree (α : ℝ) (ha : IsAlgebraic ℚ α) :
    ∃ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ), n = (minpoly ℚ α).natDegree ∧
      Fintype.card (Fin n × Bool) = 2*n ∧ (doubled B).Equalizers α ∧
      (doubled B).StrongValue α ∧ (doubled B).Uniform α ∧ (doubled B).Discounted α ∧
      (doubled B).Limit α := by
  obtain ⟨n,hd,hn,T,v,w,hv,hw,he,hs⟩ := algebraic_model α ha
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨B,x,y,hx,hy,hr,hl⟩ := balance α T v w hv hw he hs
  have eq := doubled_equal B x y hx hy hr hl
  have val := strong eq
  exact ⟨n,B,hd,by simp [mul_comm],eq,val,val.uniform,val.discounted,has_limit val⟩

end Graviterra.Absorption.Small

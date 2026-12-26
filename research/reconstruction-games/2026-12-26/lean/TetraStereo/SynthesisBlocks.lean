module
public import TetraStereo.SynthesisCost
public import TetraStereo.SynthesisTarget

@[expose] public section
/-! Graviterra · Loss and win counts of independently translated clone blocks. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I : Type} [Fintype I] [Nonempty I] {G : Game I I}
  {u v : Mix I} {θ ε α : ℝ} {l b : ℚ}


open Graviterra.Cost
variable {n p t : ℕ} {r μ : ℝ} {D Q : Matrix (Fin n) (Fin n) ℚ}
    {x y : Fin n → ℝ} {P N : Word n p}

def moved (P : Word n p) (s : Shift n p) : Word n p :=
  fun i j => (P i j).map (Equiv.addRight (s i j)).symm.toEmbedding

theorem mem_moved (P : Word n p) (s : Shift n p) (i j) (a : ZMod p) :
    a ∈ moved P s i j ↔ a+s i j ∈ P i j := by
  simp [moved]

theorem moved_wins (P N : Word n p) (s : Shift n p) :
    wins (code P N s) = positions (moved P s) := by
  ext j i
  simp [wins,code,positions,mem_moved]
  tauto

theorem moved_defeats (dis : ∀ i j, Disjoint (P i j) (N i j)) (s : Shift n p) :
    defeats (code P N s) = positions (moved N s) := by
  ext j i
  by_cases e : i.2+j.2+s i.1 j.1 ∈ N i.1 j.1
  · simp [defeats,code,positions,mem_moved,e,Finset.disjoint_right.mp (dis _ _) e]
  · simp [defeats,code,positions,mem_moved,e]

variable [NeZero p]

theorem moved_counts (cnt : Counts D Q P N ε t) (s : Shift n p) (i j) :
    (↑(moved P s i j).card : ℝ) = p * (((t:ℚ)/p) • D : Matrix _ _ ℚ) i j ∧
    (↑(moved N s i j).card : ℝ) = p * (((t:ℚ)/p) • (Q-D) : Matrix _ _ ℚ) i j ∧
    Disjoint (moved P s i j) (moved N s i j) := by
  obtain ⟨a,b,d,_⟩ := cnt i j
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  refine ⟨?_,?_,Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp d ((mem_moved _ _ _ _ _).mp hx) ((mem_moved _ _ _ _ _).mp hy)⟩
  · simp [moved,a]
    field_simp
  · simp [moved,b]
    field_simp

theorem moved_joint (cnt : Counts D Q P N ε t) (s : Shift n p) :
    (clone p x) ⬝ᵥ (fun a => ∑ b,
        (if a ∈ defeats (code P N s) b then (1:ℝ) else 0) * clone p y b) =
      (t:ℝ)/p * (x ⬝ᵥ (liftQ (Q-D) *ᵥ y)) := by
  rw [moved_defeats (fun i j => (cnt i j).2.2.1)]
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have inner (i j : Fin n) (a : ZMod p) :
      (∑ b : ZMod p, (if (i,a) ∈ positions (moved N s) (j,b) then (1:ℝ) else 0)
        * clone p y (j,b)) = ((t:ℝ)/p) * (liftQ (Q-D) i j * y j) := by
    simp only [positions,Set.mem_ofPred_eq,mem_moved,add_comm a,add_assoc,clone,←sum_mul,tally,
      (cnt i j).2.1,liftQ_apply,Matrix.sub_apply,Rat.cast_sub]
    field_simp
  simp only [dotProduct,Fintype.sum_prod_type,inner]
  simp only [clone,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,Matrix.mulVec,←mul_sum]
  conv_rhs => rw [mul_sum]
  conv_lhs => rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [dotProduct]
  field_simp

end Graviterra.Absorption.Binary

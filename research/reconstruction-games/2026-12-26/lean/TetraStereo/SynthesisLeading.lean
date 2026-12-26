module
public import TetraStereo.SynthesisBlocks

@[expose] public section
/-! Graviterra · The leading cost of the very same translated game table. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I : Type} [Fintype I] [Nonempty I] {G : Game I I}
  {u v : Mix I} {θ ε α : ℝ} {l b : ℚ}


open Graviterra.Cost Graviterra.Capped
variable {n p t : ℕ} {r μ : ℝ} {D Q : Matrix (Fin n) (Fin n) ℚ}
    {x y : Fin n → ℝ} {P N : Word n p}

theorem relax (h : Pencil.Coarse θ ε μ D Q x y) (he : ε ≤ 1) :
    Pencil.Coarse θ 1 μ D Q x y where
  degree := h.degree
  xsum := h.xsum
  ysum := h.ysum
  xpos := h.xpos
  ypos := h.ypos
  xclose i := (h.xclose i).trans_le he
  yclose i := (h.yclose i).trans_le he
  xspan := h.xspan
  yspan := h.yspan
  xind := h.xind
  yind := h.yind
  entries := h.entries
  qclose i j := (h.qclose i j).trans_le he
  dclose i j := (h.dclose i j).trans_le he
  right := h.right
  left := h.left
  normalized := h.normalized
  right_unique := h.right_unique
  left_unique := h.left_unique
  inv := h.inv

theorem scaled_law (hr : 0 < r) (h : Pencil.Coarse (r/(1+r)) 1 μ D Q x y)
    (a : ℚ) (ha : a ≠ 0) :
    Law (liftQ (a • D) - r • liftQ (a • (Q-D))) (liftQ (a • (Q-D))) x y
      (a*(μ/(1+r))) := by
  have u := pencil_law hr h
  have eq (A : Matrix (Fin n) (Fin n) ℚ) : liftQ (a • A) = (a:ℝ) • liftQ A := by
    ext i j
    simp
  have h1 : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  rw [eq,eq,smul_comm r,←smul_sub]
  refine ⟨u.xp,u.yp,u.sx,u.sy,?_,?_,?_,?_,?_⟩
  · rw [vecMul_smul,u.left,smul_zero]
  · rw [smul_mulVec,u.right,smul_zero]
  · intro z hz
    rw [vecMul_smul,smul_eq_zero] at hz
    exact u.lu z (hz.resolve_left h1)
  · intro z hz
    rw [smul_mulVec,smul_eq_zero] at hz
    exact u.ru z (hz.resolve_left h1)
  · rw [smul_mulVec,dotProduct_smul,u.mean,smul_eq_mul]

variable [NeZero p]

theorem code_certificates (ha : IsAlgebraic ℚ r) (hr : 0 < r)
    (h : Pencil.Coarse (r/(1+r)) 1 μ D Q x y) (hm : 0 < μ)
    (cnt : Counts D Q P N ε t) (ht : 0 < t) (s : Shift n p) :
    let G := code P N s
    let c := ((t:ℝ)/p * (μ/(1+r)))⁻¹
    Dual (signed (wins G) (defeats G) r) 1 c ∧ Primal (signed (wins G) (defeats G) r) 1 c := by
  have hp := NeZero.pos p
  have ht' := scaled_law hr h ((t:ℚ)/p) (by positivity)
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ht'
  have hd : Dense y := by
    apply dense_line (ratio_algebraic ha) h.yind h.ysum
    intro i
    change y i ∈ ℚ⟮r/(1+r)⟯.toSubalgebra.toSubmodule
    rw [← h.yspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hs : 0 < (t:ℝ)/p*(μ/(1+r)) := by positivity
  dsimp only
  rw [moved_wins,moved_defeats (fun i j => (cnt i j).2.2.1)]
  refine ⟨clone_dual (moved_counts cnt s) ?_,clone_primal (moved_counts cnt s) ?_⟩
  all_goals
    simp only [sub_smul,sub_sub_eq_add_sub,add_sub_right_comm]
  · exact ht'.dual hs
  · exact ht'.primal hs hd

end Graviterra.Absorption.Binary

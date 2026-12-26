module
public import TetraStereo.ClosureThreshold
public import TetraStereo.GameBinaryValues
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section
/-!
# Graviterra • Every positive algebraic threshold, with no omitted labels

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Convert the binary game at r/(1+r) to the signed menu at r. The
deterministic doubling lemma eliminates private markers.
-/

noncomputable section
namespace Graviterra.Capped
open Finset Graviterra.Absorption
open scoped Classical
variable {I : Type} [Fintype I]

theorem signs (f x : I → ℝ) (px : ∀ i, 0 < x i)
    (active : ∃ i, f i ≠ 0) (eq : ∑ i, x i * f i = 0) :
    (∃ i, 0 < f i) ∧ ∃ i, f i < 0 := by
  obtain ⟨i,ne⟩ := active
  constructor
  · by_contra! no
    have bad : ∑ j, x j * f j < 0 :=
      sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (px j).le (no j))
        ⟨i,mem_univ _,mul_neg_of_pos_of_neg (px _) (lt_of_le_of_ne (no i) ne)⟩
    linarith
  · by_contra! no
    have bad : 0 < ∑ j, x j * f j :=
      sum_pos' (fun j _ => mul_nonneg (px j).le (no j))
        ⟨i,mem_univ _,mul_pos (px _) (lt_of_le_of_ne (no i) ne.symm)⟩
    linarith

structure Menu where
  rows : Type
  cols : Type
  [fr : Fintype rows]
  [fc : Fintype cols]
  [nr : Nonempty rows]
  [nc : Nonempty cols]
  P : cols → Set rows
  N : cols → Set rows
  dis : ∀ j, Disjoint (P j) (N j)
  gain : ∀ j, (P j).Nonempty
  loss : ∀ j, (N j).Nonempty

attribute [instance] Menu.fr Menu.fc Menu.nr Menu.nc

/-- No algebraicity assumption is made in the passage from a game to a menu. -/
theorem from_binary {r : ℝ} (pos : 0 < r) (b : BinaryRealized (r / (1+r))) :
    ∃ M : Menu, Boundary M.P M.N r := by
  obtain ⟨T,_,_,G,bin,⟨x,y,hx,hy⟩,_⟩ := b
  let f := G.gap (r/(1+r))
  have nz : 1+r ≠ 0 := by linarith
  have tags (i j : T) (h : ¬ G.loop i j) : f i j = 1/(1+r) ∨ f i j = -r/(1+r) := by
    rcases bin i j with h'|h' <;> simp [f,Game.gap,h,h'] <;> field_simp <;> grind
  have nonzero (i j : T) (h : ¬ G.loop i j) : f i j ≠ 0 := by
    rcases tags i j h with eq|eq <;> rw [eq] <;> exact div_ne_zero (by linarith) nz
  have both (j : T) : (∃ i, 0 < f i j) ∧ ∃ i, f i j < 0 := by
    obtain ⟨i,h⟩ := hx.2.1 j
    exact signs (fun i => f i j) x hx.1 ⟨i,nonzero i j h⟩ (hx.2.2 j)
  let P (j : T) := {i | 0 < f i j}
  let N (j : T) := {i | f i j < 0}
  have apart (j : T) : Disjoint (P j) (N j) :=
    Set.disjoint_left.mpr fun i hi hj => (show (0 : ℝ) < f i j from hi).not_gt hj
  let M : Menu := ⟨T,T,P,N,apart,fun j => (both j).1,fun j => (both j).2⟩
  have scaled (i j : T) : rowGap P N r i j = f i j * (1+r) := by
    simp only [rowGap,P,N,Set.mem_ofPred]
    by_cases loop : G.loop i j
    · simp [f,Game.gap,loop]
    rcases tags i j loop with eq|eq
    · rw [eq,ite_eq_left (by positivity : 0 < 1/(1+r)),div_mul_cancel₀ _ nz]
    · have lt : -r / (1+r) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      rw [eq,ite_eq_right lt.not_gt,ite_eq_left lt,div_mul_cancel₀ _ nz]
  refine ⟨M,obstruct (P := P) (N := N) x hx.1 ?_,apart,?_,y,hy.1,?_⟩
  · intro j
    simp only [scaled,← mul_assoc,← sum_mul]
    rw [show (∑ i, x i * f i j) = 0 from hx.2.2 j,zero_mul]
  · intro i
    obtain ⟨j,h⟩ := hy.2.1 i
    exact (signs (f i) y hy.1 ⟨j,nonzero i j h⟩ (hy.2.2 i)).2
  · intro i
    change 0 ≤ ∑ j, y j * rowGap P N r i j
    simp only [scaled,← mul_assoc,← sum_mul]
    rw [show (∑ j, y j * f i j) = 0 from hy.2.2 i,zero_mul]

theorem algebraic_boundary {r : ℝ} (pos : 0 < r) (alg : IsAlgebraic ℚ r) :
    ∃ M : Menu, Boundary M.P M.N r := by
  apply from_binary pos
  have le : r/(1+r) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply (binary_values _ (by positivity) le).mp
  rw [div_eq_mul_inv]
  have int := isAlgebraic_iff_isIntegral.mp alg
  have ha := isAlgebraic_iff_isIntegral.mpr (IsIntegral.add isIntegral_one int)
  exact isAlgebraic_iff_isIntegral.mpr (int.mul (isAlgebraic_iff_isIntegral.mp ha.inv))

theorem threshold_spectrum {r : ℝ} (pos : 0 < r) (alg : IsAlgebraic ℚ r) :
    ∃ (R : Type) (_ : Fintype R) (C : Set (Option R) → Set (Option R)) (B : ℝ),
      Closed C ∧ 0 < B ∧ ∀ t, 0 ≤ t →
      (∀ n, Double.Guarantee C t n → t < r ∧ 1 ≤ (r-t)*n) ∧
      (t < r → ∃ n, Double.Guarantee C t n ∧ (r-t)*n ≤ B) := by
  obtain ⟨M,h⟩ := algebraic_boundary pos alg
  exact ⟨Double.Row M.rows M.cols,inferInstance,all_rivals_threshold h M.gain M.loss⟩

end Graviterra.Capped

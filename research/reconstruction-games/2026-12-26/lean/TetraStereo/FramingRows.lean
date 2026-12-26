module
public import TetraStereo.FramingRound
/-! # Graviterra · Integer extension of a partial equilibrium by independent rows

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

def row (x : Word d) (T : Matrix (Fin d) (Fin d) ℤ) (a : Fin d) : Word d
  | none => -∑ j, T a j * x (some j)
  | some i => T a i * x none

theorem score_row (x : Word d) (T : Matrix (Fin d) (Fin d) ℤ) (a : Fin d) (w : Word d) :
    score (row x T a) w =
      (T *ᵥ (fun j => w (some j)*x none - w none*x (some j))) a := by
  simp only [score,Fintype.sum_option,row,Matrix.mulVec,dotProduct,mul_sub,sum_sub_distrib,
    sum_mul,neg_mul]
  rw [neg_add_eq_sub]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem row_kernel (x : Word d) {T : Matrix (Fin d) (Fin d) ℤ} (ht : T.det ≠ 0)
    (w : Word d) : (∀ a, score (row x T a) w = 0) ↔ ray x w := by
  let v := fun j => w (some j)*x none - w none*x (some j)
  have e : (∀ a, score (row x T a) w = 0) ↔ T *ᵥ v = T *ᵥ 0 := by
    rw [Matrix.mulVec_zero,funext_iff]
    simp only [score_row,v,Pi.zero_apply]
  rw [e,(Matrix.mulVec_injective_of_det_ne_zero ht).eq_iff, funext_iff]
  simp only [v,Pi.zero_apply,sub_eq_zero,ray]

variable (x : Word (k+l)) (T : Matrix (Fin (k+l)) (Fin (k+l)) ℤ) (μ : Idx k → ℤ)
def gap : Gaps (k+l) k
  | none => fun i => -∑ j : Fin k, μ (some j)*row x T (Fin.castAdd l j) i
  | some j => fun i => μ none*row x T (Fin.castAdd l j) i

def extra (j : Fin l) := row x T (Fin.natAdd k j)

theorem int_frame (hx : ∀ i, 0 < x i) (hk : 0 < k) (ht : T.det ≠ 0)
    (hμ : ∀ a, 0 < μ a) :
    ∃ H W, Frame x (gap x T μ) (extra x T) μ H W := by
  obtain ⟨H,hH⟩ := (Set.finite_range (fun p : Idx k × Idx (k+l) =>
    |gap x T μ p.1 p.2|)).bddAbove
  obtain ⟨E,hE⟩ := (Set.finite_range (fun p : Fin l × Idx (k+l) =>
    |extra x T p.1 p.2|)).bddAbove
  obtain ⟨W,hW⟩ := (Set.finite_range μ).bddAbove
  refine ⟨max (max H E) 1,W,hx,hk,lt_of_lt_of_le zero_lt_one (le_max_right ..),hμ,
    fun a => hW ⟨a,rfl⟩,fun a i => ?_,fun j i => ?_,fun i => ?_,fun w => ?_⟩
  · exact le_trans (hH ⟨(a,i),rfl⟩) ((le_max_left ..).trans (le_max_left ..))
  · exact le_trans (hE ⟨(j,i),rfl⟩) ((le_max_right ..).trans (le_max_left ..))
  · simp only [gap,mul_neg,mul_sum]
    rw [neg_add_eq_zero]
    apply sum_congr rfl
    intros;ring
  · have eq (j : Fin k) : score (gap x T μ (some j)) w =
        μ none * score (row x T (Fin.castAdd l j)) w := by
      simp only [score,gap,mul_sum,mul_assoc]
    rw [←row_kernel x ht]
    simp only [eq,extra,mul_eq_zero,(hμ none).ne',false_or]
    exact ⟨fun ⟨a,b⟩ i => Fin.addCases a b i,fun a =>
      ⟨fun j => a (Fin.castAdd l j),fun j => a (Fin.natAdd k j)⟩⟩

end Graviterra.Isolation.Framing

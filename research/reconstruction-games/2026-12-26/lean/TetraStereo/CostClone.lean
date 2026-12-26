module
public import TetraStereo.CostCopy

/-! # Graviterra · Integrality and duality through the clone operation

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Cost
open Graviterra.Absorption Graviterra.Capped
variable {I : Type} [Fintype I] {p : ℕ} [NeZero p] {r c : ℝ} {h : ℕ}
variable {U V : I → I → Finset (ZMod p)} {P N : Matrix I I ℚ}

def signed {J : Type} (U V : J → Set J) (r δ : ℝ) : Matrix J J ℝ :=
  of (rowGap U V (r-δ))

variable (counts : ∀ i j, ((U i j).card:ℝ) = p*(P i j:ℝ) ∧ ((V i j).card:ℝ) = p*(N i j:ℝ) ∧
        Disjoint (U i j) (V i j))

include counts

theorem count_column (δ : ℝ) (i j : I) (b : ZMod p) :
    (∑ a, signed (positions U) (positions V) r δ (i,a) (j,b)) =
      p * (liftQ P - (r-δ) • liftQ N) i j := by
  obtain ⟨e,f,_⟩ := counts i j
  simp only [signed,of_apply,position_sum (fun u v => (counts u v).2.2),e,f,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,liftQ_apply]
  ring

theorem count_row (δ : ℝ) (i j : I) (b : ZMod p) :
    (∑ a, signed (positions U) (positions V) r δ (i,b) (j,a)) =
      p * (liftQ P - (r-δ) • liftQ N) i j := by
  rw [← count_column counts δ i j b]
  exact sum_congr rfl fun a _ => by simp [signed,rowGap,positions,add_comm]

theorem clone_dual (H : Dual (fun δ => liftQ P - (r-δ) • liftQ N) h c) :
    Dual (signed (positions U) (positions V) r) h c := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  intro a ha hac
  filter_upwards [H a ha hac] with δ ⟨x,hx,sx,h⟩
  refine ⟨fun z => x z.1 / p,fun z => div_nonneg (hx z.1) hp.le,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp [ZMod.card,mul_div_cancel₀ _ hp.ne',sx]
  · rintro ⟨j,b⟩
    rw [vecMul,dotProduct,Fintype.sum_prod_type]
    apply le_trans _ (h j)
    simp only [vecMul,dotProduct]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    change (∑ a, x i / p * signed _ _ _ _ (i,a) (j,b)) = _
    rw [← mul_sum,count_column counts,← mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem clone_primal (H : Primal (fun δ => liftQ P - (r-δ) • liftQ N) h c) :
    Primal (signed (positions U) (positions V) r) h c := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  intro m a hm hac
  have hac' : m/p*c < a/p := by rwa [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hp]
  filter_upwards [H _ _ (div_pos hm hp) hac'] with δ ⟨z,hz,sz⟩
  refine ⟨fun e => z e.1,?_,?_⟩
  · rintro ⟨i,b⟩
    refine ((div_le_iff₀ hp).mp (hz i)).trans ?_
    rw [mulVec,dotProduct,mulVec,dotProduct,Fintype.sum_prod_type,sum_mul]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    change _ = (∑ a, signed _ _ _ _ (i,b) (j,a) * (z j:ℝ))
    rw [← sum_mul,count_row counts]
    ring
  · rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← mul_sum]
    exact le_trans (le_of_eq (by ring : _ = δ^h * (∑ j, (z j:ℝ)) * p)) ((le_div_iff₀ hp).mp sz)

end Graviterra.Cost

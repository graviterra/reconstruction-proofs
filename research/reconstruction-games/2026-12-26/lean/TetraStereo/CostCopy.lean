module
public import TetraStereo.CostCompose
public import TetraStereo.CountPlan
public import TetraStereo.ClosureDoubling

/-! # Graviterra · Realizing all rational block counts at a single order

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Cost
open Graviterra.Absorption Graviterra.Capped
variable {I : Type} [Fintype I]

/-- Copied words may include entirely blank blocks. Only one common
row of strictly mixed blocks is required for the sign separation. -/
theorem copy_words (P N : Matrix I I ℚ)
    (h : ∀ i j, (0 < P i j ∧ 0 < N i j ∧ P i j + N i j < 1) ∨ (P i j = 0 ∧ N i j = 0))
    (hs : ∃ i, ∀ j, 0 < P i j) :
    ∃ (p : ℕ) (_ : NeZero p) (U V : I → I → Finset (ZMod p)),
      (∀ i j, ((U i j).card:ℝ) = p*(P i j:ℝ) ∧ ((V i j).card:ℝ) = p*(N i j:ℝ) ∧
        Disjoint (U i j) (V i j)) ∧
      ∃ i, ∀ j k (s : ZMod p), j ≠ k ∨ s ≠ 0 →
        ∃ u, u ∈ U i j ∧ u+s ∈ V i k := by
  let D := of fun i j => if 0 < P i j then P i j else 1/3
  let Q := of fun i j => if 0 < P i j then P i j + N i j else 2/3
  have ok (i j) : 0 < D i j ∧ D i j < Q i j ∧ Q i j < 1 := by
    rcases h i j with ⟨p,n,a⟩|⟨p,_⟩
    · simpa [D,Q,p] using And.intro n a
    · norm_num [D,Q,p]
  obtain ⟨d,B,hd,H⟩ := denominator_words D Q ok
  let p := (B+1)*d
  have hp : 0 < p := Nat.mul_pos (Nat.succ_pos _) hd
  let hp' : NeZero p := ⟨hp.ne'⟩
  obtain ⟨U,V,hc,sep⟩ := H p ((Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ hd))
  have exactp : p/d*d = p := Nat.div_mul_cancel (dvd_mul_left d _)
  refine ⟨p,hp',fun i j => if 0 < P i j then U i j else ∅,
    fun i j => if 0 < P i j then V i j else ∅,?_,?_⟩
  · intro i j
    rcases h i j with ⟨a,_,_⟩|⟨a,b⟩
    · simpa [exactp,D,Q,a] using hc i j
    · simp [a,b]
  · obtain ⟨i,hi⟩ := hs
    refine ⟨i,fun j k s g => ?_⟩
    simpa [hi] using sep i j i k s (by simpa using g)

variable {p : ℕ} [NeZero p]

def positions (P : I → I → Finset (ZMod p)) (e : I × ZMod p) :=
  {a : I × ZMod p | a.2 + e.2 ∈ P a.1 e.1}

omit [Fintype I] [NeZero p] in
theorem marked {U V : I → I → Finset (ZMod p)}
    (dis : ∀ i j, Disjoint (U i j) (V i j))
    (hs : ∃ i, ∀ j k (s : ZMod p), j ≠ k ∨ s ≠ 0 → ∃ u, u ∈ U i j ∧ u+s ∈ V i k) :
    (∀ e, Disjoint (positions U e) (positions V e)) ∧
    (∀ e f, e ≠ f → ∃ a, a ∈ positions U e ∧ a ∈ positions V f) := by
  obtain ⟨i,hi⟩ := hs
  refine ⟨fun e => Set.disjoint_left.mpr fun a h₁ h₂ =>
    disjoint_left.mp (dis a.1 e.1) h₁ h₂,?_⟩
  rintro ⟨j,b⟩ ⟨k,c⟩ ne
  obtain ⟨u,hu,hv⟩ := hi j k (c-b) (by
    by_contra! e
    exact ne (Prod.ext e.1 (sub_eq_zero.mp e.2).symm))
  refine ⟨(i,u-b),?_,?_⟩
  · simpa [positions] using hu
  · simpa [positions,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hv

omit [Fintype I] in
theorem position_sum {U V : I → I → Finset (ZMod p)}
    (dis : ∀ i j, Disjoint (U i j) (V i j)) (i j : I) (b : ZMod p) (t : ℝ) :
    (∑ a : ZMod p, rowGap (positions U) (positions V) t (i,a) (j,b)) =
      (U i j).card - t * (V i j).card := by
  have gap (a : ZMod p) : rowGap (positions U) (positions V) t (i,a) (j,b) =
      (if a+b ∈ U i j then (1:ℝ) else 0) - (if a+b ∈ V i j then t else 0) := by
    by_cases h : a+b ∈ U i j
    · have h' := disjoint_left.mp (dis i j) h
      simp [rowGap,positions,h,h']
    · by_cases h' : a+b ∈ V i j <;> simp [rowGap,positions,h,h']
  have eq (S : Finset (ZMod p)) (x : ℝ) :
      (∑ a : ZMod p, if a+b ∈ S then x else 0) = S.card*x := by
    rw [show (∑ a : ZMod p, if a+b ∈ S then x else 0) =
      ∑ a : ZMod p, if a ∈ S then x else 0 from
        Equiv.sum_comp (Equiv.addRight b) (fun a => if a ∈ S then x else 0)]
    simp
  simp only [gap,sum_sub_distrib,eq,mul_one,mul_comm t]

end Graviterra.Cost

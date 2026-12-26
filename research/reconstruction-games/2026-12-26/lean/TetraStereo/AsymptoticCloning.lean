module
public import TetraStereo.AsymptoticPlans
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}


open Capped
variable {p : ℕ} [NeZero p]
variable {U V : I → I → Finset (ZMod p)} {P N : Matrix I I ℚ}

theorem clone_cheap
    (counts : ∀ i j, ((U i j).card:ℝ) = p*(P i j:ℝ) ∧ ((V i j).card:ℝ) = p*(N i j:ℝ) ∧
        Disjoint (U i j) (V i j))
    {ε : ℝ} (ok : Cheap (signed (positions U) (positions V) r) h c ε δ) :
    Cheap (fun t => liftQ P - (r-t) • liftQ N) h c ε δ := by
  obtain ⟨x,win,le⟩ := ok
  let y (j : I) := ∑ b, x (j,b)
  refine ⟨y,⟨fun i => Nat.cast_nonneg _,fun i => ?_⟩,?_⟩
  · have w := sum_le_sum (s:=univ) fun a => fun _ => win.2 (i,a)
    have eq (a) :
        (signed (positions U) (positions V) r δ *ᵥ naturalVec x) (i,a) =
        ∑ z : I × ZMod p, signed (positions U) (positions V) r δ (i,a) z * x z := rfl
    simp only [eq,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at w
    rw [sum_comm] at w
    have hp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_one]
    refine w.trans_eq ?_
    rw [Fintype.sum_prod_type,mulVec,dotProduct,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [←sum_mul,count_column counts,naturalVec,y,Nat.cast_sum,mul_assoc]
    rw [mul_sum,mul_sum]
  · rw [show volume (naturalVec y) = volume (naturalVec x) by
      simp [volume,naturalVec,y,Fintype.sum_prod_type]]
    exact le

theorem clone_spike
    (counts : ∀ i j, ((U i j).card:ℝ) = p*(P i j:ℝ) ∧ ((V i j).card:ℝ) = p*(N i j:ℝ) ∧
        Disjoint (U i j) (V i j))
    (H : Spike (fun t => liftQ P - (r-t) • liftQ N) h c n) :
    Spike (signed (positions U) (positions V) r) h c n := by
  obtain ⟨ρ,hρ,bad⟩ := H
  exact ⟨ρ,hρ,bad.mono fun _ h e => h (clone_cheap counts e)⟩

theorem cheap_of_budget {P N : I → Set I} {k : ℕ} {ε : ℝ} (hd : 0 < δ)
    (b : budget P N (r-δ) k) (cost : δ^h*k ≤ c+ε) : Cheap (signed P N r) h c ε δ := by
  obtain ⟨z,le,w⟩ := b
  refine ⟨z,⟨fun i => Nat.cast_nonneg _,fun i => ?_⟩,?_⟩
  · simpa [signed,naturalVec,mulVec,dotProduct,mul_comm] using w i trivial
  apply le_trans _ cost
  exact mul_le_mul_of_nonneg_left (by unfold volume naturalVec;exact_mod_cast le) (pow_nonneg hd.le _)


end Graviterra.Cost

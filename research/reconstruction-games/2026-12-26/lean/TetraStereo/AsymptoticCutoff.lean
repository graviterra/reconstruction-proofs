module
public import TetraStereo.AsymptoticCap
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {T U : ℕ}

/-- Nonnegative dual with an explicit propagated integer budget. -/
def Transit (P N : J → Set I) (r : ℝ) (S : Set I) (T U : ℕ) :=
  ∃ u : blocked P N r S → ℝ, (∀ i, 0 ≤ u i) ∧
    (∀ j, (∑ i : blocked P N r S, u i * rowGap P N r i.val j) ≤
      -hit P N (rest P N r S) j) ∧ (∑ i, u i)*T ≤ (U:ℝ)

theorem Transit.sound (tr : Transit P N r S T U) (ht : t < r) (win : Wins P N t S x)
    (bd : (r-t)^(n+1) * (∑ j, x j) ≤ T) :
    (r-t)^n * (∑ j, future P N r S x j) ≤ U := by
  obtain ⟨u,hu,h,lim⟩ := tr
  let B := blocked P N r S
  have hp := sub_nonneg.mpr ht.le
  have bd' : -(∑ i, u i)*(T:ℝ) ≤ ∑ i : B, u i * score P N r ((r-t)^n • x) i.val := by
    rw [← sum_neg_distrib,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [neg_mul,← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (hu i)
    have g := (win.2 _ i.property.1).trans (score_bound ht.le win.1 i.property.1)
    have e := (mul_le_mul_of_nonneg_left (mass_le (P:=P) (N:=N) (S:=S) win.1)
      (pow_nonneg hp _)).trans bd
    rw [pow_succ] at e
    rw [score_scale]
    linarith [mul_le_mul_of_nonneg_left g (pow_nonneg hp n),pow_nonneg hp n]
  have cost : (∑ i : B, u i * score P N r ((r-t)^n • x) i.val) ≤
      -mass P N (rest P N r S) ((r-t)^n • x) := by
    simp only [mass,score,mul_sum]
    rw [sum_comm,←sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    have nn : 0 ≤ ((r-t)^n • x) j := mul_nonneg (pow_nonneg hp _) (win.1 j)
    simpa only [mul_sum,mul_left_comm (u _) (((r-t)^n • x) j),mul_neg] using
      mul_le_mul_of_nonneg_left (h j) nn
  have e : mass P N (rest P N r S) ((r-t)^n • x) = (r-t)^n * mass P N (rest P N r S) x :=
    by simp [mass,mul_assoc,mul_sum]
  rw [e] at cost
  rw [future_sum];linarith

/-- A finite disjunction of ordinary non-strict linear feasibility tests
for any fixed integer T and M. -/
def Cutoff (P N : J → Set I) (r : ℝ) (M : ℕ) : ℕ → Set I → ℕ → Prop
  | 0, _, T => T ≤ M
  | n+1, S, T => T ≤ M ∧ ∃ U : ℕ, U ≤ M ∧ Transit P N r S T U ∧
      Cap (block P N r S) ((T:ℝ)+U) M ∧ Cutoff P N r M n (rest P N r S) U

theorem cutoff_eventual (P N : J → Set I) (r : ℝ) (n : ℕ) (S : Set I) (T : ℕ) :
    ∀ᶠ M : ℕ in atTop, Cutoff P N r M n S T := by
  induction n generalizing S T with
  | zero => simpa only [Cutoff] using eventually_ge_atTop T
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := contraction_certificate P N r S
    obtain ⟨U,lim⟩ := exists_nat_gt ((∑ i, u i)*T)
    filter_upwards [eventually_ge_atTop T,eventually_ge_atTop U,ih (rest P N r S) U,
      cap_eventual (block P N r S) block_inert ((T:ℝ)+U)] with M t z rec' b
    rw [Cutoff]
    exact ⟨t,U,z,⟨u,hu,h,lim.le⟩,b,rec'⟩


end Graviterra.Capped.Peel

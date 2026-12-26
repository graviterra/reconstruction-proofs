module
public import TetraStereo.AsymptoticWindowFit
public import TetraStereo.AsymptoticCandidates
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I]
open Poly Transfer.IntegralKernel

/-- Replace the only integer closure by the explicit constraints
from the power basis and the finite integer windows. -/
def concrete (h : IsAlgebraic ℚ r) (A : I → J → ℝ) (ha : ∀ i j, A i j ∈ ℚ⟮r⟯)
    (M n : ℕ) (b : I → ℝ) :=
  if n = 0 then FiniteFit h A ha M b else
    ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧ ∀ i, b i ≤ evalR A z i

theorem concrete_iff (h : IsAlgebraic ℚ r) (A : I → J → ℝ) (ha : ∀ i j, A i j ∈ ℚ⟮r⟯)
    (M n : ℕ) (b : I → ℝ) : concrete h A ha M n b ↔ Correct A M n b := by
  simp only [concrete,Correct,fit_iff]

def StageProfile (P N : J → Set I) (h : IsAlgebraic ℚ r) (M : ℕ) (τ : ℝ) :
    ℕ → Set I → (J → ℝ) → Prop
  | 0, S, y => (∀ j, ∃ k : ℕ, k ≤ M ∧ y j = k) ∧ ∀ i ∈ S, 1-τ ≤ score P N r y i
  | n+1, S, y => (∀ j, 0 ≤ y j) ∧ (∀ i ∈ S, 0-τ ≤ score P N r y i) ∧
    ∃ v : J → ℝ, (∀ j, 0 ≤ v j) ∧ StageProfile P N h M τ n (rest P N r S) v ∧
      concrete h (block P N r S) (block_mem _ _ _ _) M n (shortfall P N r S n y v)

theorem stageProfile_iff (h : IsAlgebraic ℚ r) (M n : ℕ) (τ : ℝ) (S : Set I) (y : J → ℝ) :
    StageProfile P N h M τ n S y ↔ Profile P N r M τ n S y := by
  induction n generalizing S y with
  | zero => simp only [StageProfile,Profile]
  | succ n ih => simp only [StageProfile,Profile,ih,concrete_iff]

variable {X : Type} {F : Forms ℚ⟮r⟯ X}

theorem test_concrete (h : IsAlgebraic ℚ r) {A : I → J → ℝ} (ha : ∀ i j, A i j ∈ ℚ⟮r⟯)
    (M n : ℕ) {b : X → I → ℝ} (hb : ∀ i, F.Is fun x => b x i) :
    Test F (fun x => concrete h A ha M n (b x)) := by
  by_cases hn : n = 0
  · simpa only [concrete,hn,↓reduceIte] using fit_test h ha M hb
  simp only [concrete,hn,↓reduceIte]
  have ht : Test (Poly.extend F J) (fun x => ∀ i, b x.1 i ≤ evalR A x.2 i) :=
    Test.all fun i => Test.le (Forms.keep (hb i))
      (Forms.eval ha (f:=fun z : X × (J → ℝ) => z.2) F.coord i)
  exact ht.elim


theorem test_stage (P N : J → Set I) (h : IsAlgebraic ℚ r) (M n : ℕ) (S : Set I)
    {f : X → J → ℝ} (hf : ∀ j, F.Is fun x => f x j) {g : X → ℝ} (hg : F.Is g) :
    Test F (fun x => StageProfile P N h M (g x) n S (f x)) := by
  induction n generalizing X S with
  | zero =>
    simp only [StageProfile]
    exact (Test.naturals hf M).conj (test_margin P N S hf (Forms.sub (F.const (one_mem _)) hg))
  | succ n ih =>
    simp only [StageProfile]
    refine (Test.all fun j => Test.le (F.const (zero_mem _)) (hf j)).conj
      ((test_margin P N S hf (Forms.sub (F.const (zero_mem _)) hg)).conj ?_)
    let v : X × (J → ℝ) → J → ℝ := Prod.snd
    let b (z : X × (J → ℝ)) := shortfall P N r S n (f z.1) z.2
    have hb (i) : (Poly.extend F J).Is fun z => b z i := by
      by_cases hi : i ∈ chargedSet P N r S
      · simp only [b,shortfall,hi,↓reduceIte]
        have hn : need n ∈ ℚ⟮r⟯ := by unfold need;split <;> simp
        have hd (i j) : drain P N i j ∈ ℚ⟮r⟯ := by unfold drain;split_ifs <;> simp
        exact Forms.sub (Forms.keep (Forms.sub (F.const hn) (Forms.eval hd hf i)))
          (score_form P N (f:=v) F.coord i)
      simp only [b,shortfall,hi,↓reduceIte]
      exact (Poly.extend F J).const (zero_mem _)
    exact ((ih (rest P N r S) (f:=v) F.coord (Forms.keep hg)).conj
      (test_concrete h (block_mem _ _ _ _) M n hb)).elim


end Graviterra.Capped.Peel

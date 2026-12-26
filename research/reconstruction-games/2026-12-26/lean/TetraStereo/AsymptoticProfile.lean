module
public import TetraStereo.AsymptoticBlock
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


def need (n : ℕ) : ℝ := if n = 0 then 1 else 0

def shortfall (P N : J → Set I) (r : ℝ) (S : Set I) (n : ℕ) (y v : J → ℝ) (i : I) :=
  if i ∈ chargedSet P N r S then need n - evalR (drain P N) y i - score P N r v i else 0

def Correct (A : I → J → ℝ) (M n : ℕ) (b : I → ℝ) :=
  if n = 0 then Fit A M b else ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧ ∀ i, b i ≤ evalR A z i

/-- Finite cutoff version of the limiting profile in ONE and THREE-LIMIT.
Only the base inequalities have to be relaxed, because each later block
is represented by the whole residual vector, including deeper corrections. -/
def Profile (P N : J → Set I) (r : ℝ) (M : ℕ) (τ : ℝ) :
    ℕ → Set I → (J → ℝ) → Prop
  | 0, S, y => (∀ j, ∃ k : ℕ, k ≤ M ∧ y j = k) ∧ ∀ i ∈ S, 1-τ ≤ score P N r y i
  | n+1, S, y => (∀ j, 0 ≤ y j) ∧ (∀ i ∈ S, 0-τ ≤ score P N r y i) ∧
    ∃ v : J → ℝ, (∀ j, 0 ≤ v j) ∧ Profile P N r M τ n (rest P N r S) v ∧
      Correct (block P N r S) M n (shortfall P N r S n y v)

open Poly
variable {X : Type} {F : Forms ℚ⟮r⟯ X}

omit [Fintype J] in
theorem row_mem (P N : J → Set I) (r : ℝ) (i : I) (j : J) : rowGap P N r i j ∈ ℚ⟮r⟯ := by
  have h : r ∈ ℚ⟮r⟯ := IntermediateField.mem_adjoin_simple_self _ _
  unfold rowGap;split_ifs <;> simp [h]

theorem block_mem (P N : J → Set I) (r : ℝ) (S : Set I) (i : I) (j : J) :
    block P N r S i j ∈ ℚ⟮r⟯ := by unfold block;split;exact row_mem _ _ _ _ _;simp

theorem score_form (P N : J → Set I) {f : X → J → ℝ} (hf : ∀ j, F.Is fun x => f x j) (i : I) :
    F.Is fun x => score P N r (f x) i :=
  Forms.sum (f:=fun j x => f x j * rowGap P N r i j) univ fun j _ =>
    Forms.mul' (row_mem _ _ _ _ _) (hf j)

variable [Fintype I]
theorem test_correct (h : IsAlgebraic ℚ r) {A : I → J → ℝ} (ha : ∀ i j, A i j ∈ ℚ⟮r⟯)
    (M n : ℕ) {b : X → I → ℝ} (hb : ∀ i, F.Is fun x => b x i) :
    Test F (fun x => Correct A M n (b x)) := by
  by_cases hn : n = 0
  · simpa only [Correct,hn,↓reduceIte] using Test.fit h ha M hb
  simp only [Correct,hn,↓reduceIte]
  have ht : Test (Poly.extend F J) (fun x => ∀ i, b x.1 i ≤ evalR A x.2 i) :=
    Test.all fun i => Test.le (Forms.keep (hb i))
      (Forms.eval ha (f:=fun z : X × (J → ℝ) => z.2) F.coord i)
  exact ht.elim

theorem test_margin (P N : J → Set I) (S : Set I) {f : X → J → ℝ}
    (hf : ∀ j, F.Is fun x => f x j) {g : X → ℝ} (hg : F.Is g) :
    Test F (fun x => ∀ i ∈ S, g x ≤ score P N r (f x) i) := by
  have ht : Test F (fun x => ∀ i : S, g x ≤ score P N r (f x) i) :=
    Test.all fun i => Test.le hg (score_form P N hf i)
  exact ht.iff fun x => ⟨fun a i hi => a ⟨i,hi⟩,fun a i => a i i.2⟩

theorem test_profile (P N : J → Set I) (h : IsAlgebraic ℚ r) (M n : ℕ) (S : Set I)
    {f : X → J → ℝ} (hf : ∀ j, F.Is fun x => f x j) {g : X → ℝ} (hg : F.Is g) :
    Test F (fun x => Profile P N r M (g x) n S (f x)) := by
  induction n generalizing X S with
  | zero =>
    simp only [Profile]
    exact (Test.naturals hf M).conj (test_margin P N S hf (Forms.sub (F.const (one_mem _)) hg))
  | succ n ih =>
    simp only [Profile]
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
      (test_correct h (block_mem _ _ _ _) M n hb)).elim


end Graviterra.Capped.Peel

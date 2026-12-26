module
public import TetraStereo.AsymptoticCompiled
public import TetraStereo.AsymptoticEnumeration
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open scoped Classical IntermediateField
noncomputable section
variable {J : Type} [Fintype J] {r : ℝ}

/-- Power-basis specialization. Lists of indices use any full enumeration,
and may be supplied directly to compile, as in table. -/
def caption (ha : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯) :=
  let B := IntermediateField.adjoin.powerBasis ha.isIntegral
  compile (Matrix.of A) univ.toList univ.toList (List.finRange B.dim)
    (fun x i => B.basis.repr x i)

def splitMap (ha : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯) (j : J) (i : I) : ℝ :=
  (caption ha A).1 j i

def window (V : J → I → ℝ) (u : J → ℤ) (M : ℕ) : Finset ℤ :=
  let C := ⌈(∑ k, |(u k:ℝ)|)*(size V * M)⌉
  Icc (-C) C

def Bounded (ha : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯) (M : ℕ) (b : I → ℝ) :=
  let V := splitMap ha A
  let H := (caption ha A).2
  let y := evalR V b
  (∀ i, |b i| ≤ M) ∧ evalR (fun i j => (A i j:ℝ)) y = b ∧
    ∀ k, ∃ n ∈ window V (H k) M, (∑ j, H k j * y j) = n

theorem bounded_iff (ha : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯) (M : ℕ) (b : I → ℝ) :
    Bounded ha A M b ↔
    (∀ i, |b i| ≤ M) ∧ b ∈ closure (lattice fun i j => (A i j:ℝ)) := by
  let B := IntermediateField.adjoin.powerBasis ha.isIntegral
  let V := splitMap ha A
  let H := (caption ha A).2
  erw [compile_iff ha (Matrix.of A) univ.toList (by simp) univ.toList (by simp)
    (List.finRange B.dim) (by simp) B.basis]
  refine and_congr_right fun hb => and_congr_right fun _ => forall_congr' fun k =>
    ⟨fun ⟨n,_,e⟩ => ⟨n,e⟩,?_⟩
  rintro ⟨n,e⟩
  have en : (∑ j, H k j * evalR V b j) = (n:ℝ) := e
  have l : |(n:ℝ)| ≤ (∑ j, |(H k j:ℝ)|)*(size V * M) := by
    rw [← en]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa using growth V b zero_le_one (Nat.cast_nonneg M) (fun i => by simpa using hb i) j
  have le := abs_le.mp (l.trans (Int.le_ceil _))
  refine ⟨n,mem_Icc.mpr ?_,e⟩
  change -⌈(∑ j, |(H k j:ℝ)|)*(size V * M)⌉ ≤ n ∧ n ≤ ⌈(∑ j, |(H k j:ℝ)|)*(size V * M)⌉
  exact_mod_cast le
end

end Graviterra.Transfer.IntegralKernel

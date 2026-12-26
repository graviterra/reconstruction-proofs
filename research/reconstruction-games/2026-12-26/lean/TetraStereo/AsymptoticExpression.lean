module
public import TetraStereo.AsymptoticDenominator
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open Module
open scoped IntermediateField
variable {J L : Type} [Fintype J] [DecidableEq I] [DecidableEq J]
variable {K : IntermediateField ℚ ℝ}

/-- Coordinate table of the homogeneous system Qᵀu−v=0. -/
def equations (q : I → J → L → ℚ) (one : L → ℚ) (r : J × L) : I ⊕ J → ℚ :=
  Sum.elim (fun i => q i r.1 r.2) (fun j => if j = r.1 then -one r.2 else 0)

def columns (l : List (I ⊕ J)) (rows : List (J × L)) (q : I → J → L → ℚ) (one : L → ℚ) :=
  rational l rows (equations q one)

def projected (l : List (I ⊕ J)) (rows : List (J × L)) (q : I → J → L → ℚ) (one : L → ℚ)
    (k : I ⊕ J) (i : I) : ℤ := columns l rows q one k (.inl i)

omit [DecidableEq I] in
theorem equations_iff (B : Basis L ℚ K) (Q : I → J → K) (z : I ⊕ J → ℤ) :
    (∀ j, discrepancy (fun i j => (Q i j:ℝ)) (z ∘ Sum.inl) (z ∘ Sum.inr) j = 0) ↔
    ∀ r : J × L, (∑ m, (z m:ℚ) * equations (fun i j k => B.repr (Q i j) k)
      (fun k => B.repr 1 k) r m) = 0 := by
  let d (j : J) : K := ∑ i, (z (.inl i)) • Q i j - (z (.inr j)) • (1:K)
  have field (j) : discrepancy (fun i j => (Q i j:ℝ)) (z ∘ Sum.inl) (z ∘ Sum.inr) j = 0 ↔
      d j = 0 := by
    rw [← Subtype.val_injective.eq_iff (a:=d j)]
    simp [d,discrepancy,zsmul_eq_mul]
  have e (j) (k) :
      (∑ m, (z m:ℚ) * equations (fun i j l => B.repr (Q i j) l)
        (fun l => B.repr 1 l) (j,k) m) = B.repr (d j) k := by
    rw [Fintype.sum_sum_type]
    simp only [d,map_sub,map_sum,map_zsmul]
    simp [equations,mul_ite,zsmul_eq_mul,sub_eq_add_neg]
  simp only [field]
  constructor
  · rintro h ⟨j,k⟩
    rw [e,h,map_zero];rfl
  intro h j
  apply B.repr.injective
  ext k
  rw [← e,h,map_zero];rfl

theorem relation_iff (B : Basis L ℚ K) (Q : I → J → K)
    (l : List (I ⊕ J)) (hi : ∀ i, i ∈ l)
    (rows : List (J × L)) (hr : ∀ r, r ∈ rows) (z : I ⊕ J → ℤ) :
    (∀ j, discrepancy (fun i j => (Q i j:ℝ)) (z ∘ Sum.inl) (z ∘ Sum.inr) j = 0) ↔
    ∃ w : I ⊕ J → ℤ, z = ∑ k, w k • columns l rows (fun i j a => B.repr (Q i j) a)
      (fun a => B.repr 1 a) k := by
  rw [equations_iff B Q z,rational_iff l hi rows hr];rfl


end Graviterra.Transfer.IntegralKernel

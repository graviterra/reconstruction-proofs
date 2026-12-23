module
public import TetraStereo.TransformDefs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Graviterra · Choosing coordinate rows without changing the signed patterns
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Sweep
open Finset Matrix

private def reals {I : Type} (M : Matrix I I ℤ) : Matrix I I ℝ :=
  M.map (fun x : ℤ => (x : ℝ))

/-- Multiplying the adjugate by the determinant keeps the diagonal positive. -/
private theorem basis_change {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℤ) (inj : Function.Injective (reals M).mulVec) :
    ∃ (B : Matrix I I ℤ) (s : ℤ), 0 < s ∧ M * B = s • (1 : Matrix I I ℤ) ∧
      Function.Bijective (reals B).mulVec := by
  have u : IsUnit (reals M) := Matrix.mulVec_injective_iff_isUnit.mp inj
  have t : (M.det : ℝ) ≠ 0 := by
    rw [Int.cast_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero
  have a : M.det ≠ 0 := fun h => t (by rw [h, Int.cast_zero])
  let B := M.det • M.adjugate
  let s := M.det * M.det
  have pos : 0 < s := mul_self_pos.mpr a
  have eq : M * B = s • (1 : Matrix I I ℤ) := by
    unfold B s
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  have db : B.det ≠ 0 := by
    have l : (M * B).det ≠ 0 := by
      rw [eq, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ pos.ne'
    rw [Matrix.det_mul] at l
    exact fun h => l (by rw [h, mul_zero])
  have detB : (reals B).det ≠ 0 := by
    unfold reals
    rw [← Int.cast_det]
    exact_mod_cast db
  have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr detB)
  exact ⟨B, s, pos, eq, Matrix.mulVec_injective_iff_isUnit.mpr unit,
    Matrix.mulVec_surjective_iff_isUnit.mpr unit⟩

variable {d n : ℕ} (a : ℕ → Fin (d+1) → ℤ)
  (gp : ∀ T ⊆ Finset.range n, T.card = d+1 → ∀ x, (∀ i ∈ T, value a x i = 0) → x = 0)
  (D : Finset ℕ) (sub : D ⊆ Finset.range n) (card : D.card = d+1)

include gp sub card in
/-- Before normalization every evaluation is preserved under a single linear equivalence. -/
theorem transform_equiv :
    ∃ (b : ℕ → ↥D → ℤ) (L : (↥D → ℝ) ≃ₗ[ℝ] (Fin (d+1) → ℝ)) (s : ℤ), 0 < s ∧
      (∀ i j : ↥D, b i j = if i = j then s else 0) ∧
      ∀ x i, valD b x i = value a (L x) i := by
  let e : ↥D ≃ Fin (d+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card])
  let shift : (↥D → ℝ) ≃ₗ[ℝ] (Fin (d+1) → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  let A : ℕ → ↥D → ℤ := fun i j => a i (e j)
  let M : Matrix D D ℤ := Matrix.of fun i j => A i j
  have align (v : ↥D → ℝ) (i : ℕ) : valD A v i = value a (shift v) i := by
    unfold valD value
    rw [← e.sum_comp (fun j => (a i j : ℝ) * shift v j)]
    apply sum_congr rfl
    intro j _
    have h : shift v (e j) = v j := congrArg v (e.symm_apply_apply j)
    rw [h]
  have inj : Function.Injective (reals M).mulVec := by
    intro v y h
    apply sub_eq_zero.mp
    apply shift.injective
    rw [map_zero]
    apply gp D sub card
    intro i hi
    rw [← align]
    change ((reals M).mulVec (v - y)) (⟨i, hi⟩ : ↥D) = 0
    rw [Matrix.mulVec_sub, h, sub_self]
    rfl
  obtain ⟨B, s, pos, eq, hB⟩ := basis_change M inj
  let L := (LinearEquiv.ofBijective (reals B).mulVecLin hB).trans shift
  let b : ℕ → ↥D → ℤ := fun i j => ∑ k, A i k * B k j
  refine ⟨b, L, s, pos, ?_, ?_⟩
  · intro i j
    change (M * B) i j = _
    rw [eq, Matrix.smul_apply, Matrix.one_apply]
    simp
  · intro v i
    change valD b v i = value a (shift ((reals B).mulVec v)) i
    rw [← align]
    unfold valD
    simp only [b, Int.cast_sum, Int.cast_mul, Finset.sum_mul, reals, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Finset.mul_sum, mul_assoc]
    rw [sum_comm]

include gp sub card in
/-- Normalize the distinguished rows individually. Every evaluation in the original
system is now the new evaluation times a strictly positive row weight. -/
theorem normalized_equiv :
    ∃ (b : ℕ → ↥D → ℤ) (L : (↥D → ℝ) ≃ₗ[ℝ] (Fin (d+1) → ℝ)) (q : ℕ → ℝ),
      (∀ i, 0 < q i) ∧ (∀ i j : ↥D, b i j = if i = j then 1 else 0) ∧
      ∀ x i, value a (L x) i = q i * valD b x i := by
  obtain ⟨A, L, s, pos, diag, he⟩ := transform_equiv a gp D sub card
  let b : ℕ → ↥D → ℤ := fun i j => if i ∈ D then (if i = j.val then 1 else 0) else A i j
  let q : ℕ → ℝ := fun i => if i ∈ D then (s : ℝ) else 1
  have diag' (i j : ↥D) : b i j = if i = j then 1 else 0 := by
    simp [b, i.property]
  refine ⟨b, L, q, ?_, diag', ?_⟩
  · intro i
    unfold q
    split
    · exact_mod_cast pos
    · exact one_pos
  · intro x i
    rw [← he]
    unfold valD
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hi : i ∈ D
    · let k : ↥D := ⟨i, hi⟩
      change (A k j : ℝ) * x j = q i * ((b k j : ℝ) * x j)
      rw [diag, diag']
      by_cases h : k = j <;> simp [h, q, hi]
    · simp [b, q, hi]

include gp sub card in
/-- The coordinate transformation preserves all valid subsets. General position
forces every external row to have full support in the new coordinates. -/
theorem transform :
    ∃ b : ℕ → ↥D → ℤ, (∀ i : ↥D, b i i = 1) ∧
      (∀ i j : ↥D, i ≠ j → b i j = 0) ∧
      (∀ i ∈ Finset.range n, i ∉ D → ∀ j : ↥D, b i j ≠ 0) ∧
      (∀ T ⊆ Finset.range n, T.card = d+1 → ∀ x, (∀ i ∈ T, valD b x i = 0) → x = 0) ∧
      (∀ S, valid a n S ↔ validD b n S) := by
  obtain ⟨b, L, q, hq, diag, he⟩ := normalized_equiv a gp D sub card
  have vanish (x : ↥D → ℝ) (i : ℕ) : value a (L x) i = 0 ↔ valD b x i = 0 := by
    rw [he, mul_eq_zero, or_iff_right (hq i).ne']
  have pos (x : ↥D → ℝ) (i : ℕ) : 0 < value a (L x) i ↔ 0 < valD b x i := by
    rw [he, mul_pos_iff_of_pos_left (hq i)]
  have gp' (T : Finset ℕ) (subT : T ⊆ range n) (size : T.card = d+1)
      (x : ↥D → ℝ) (h : ∀ i ∈ T, valD b x i = 0) : x = 0 := by
    apply L.injective
    rw [map_zero]
    exact gp _ subT size _ fun i hi => (vanish x i).mpr (h i hi)
  refine ⟨b, fun i => by rw [diag, ite_eq_left rfl], fun i j h => by rw [diag, ite_eq_right h],
    ?_, gp', ?_⟩
  · intro i hi out j hzero
    let T := insert i (D.erase j.val)
    have tsub : T ⊆ range n := insert_subset_iff.mpr ⟨hi, (erase_subset _ _).trans sub⟩
    have size : T.card = d+1 := by
      unfold T
      rw [card_insert_of_notMem (fun h => out (mem_erase.mp h).2),
        card_erase_of_mem j.property, card]
      omega
    let x : ↥D → ℝ := Pi.single j 1
    have val (k : ℕ) : valD b x k = (b k j : ℝ) := by
      simp [valD, x, Pi.single_apply, mul_ite]
    have h : x = 0 := by
      apply gp' T tsub size
      intro k hk
      rw [val]
      rcases mem_insert.mp hk with rfl | hk
      · rw [hzero, Int.cast_zero]
      · obtain ⟨hne, hmem⟩ := mem_erase.mp hk
        let l : ↥D := ⟨k, hmem⟩
        have neq : l ≠ j := fun heq => hne (congrArg Subtype.val heq)
        change (b l j : ℝ) = 0
        rw [diag, ite_eq_right neq, Int.cast_zero]
    simpa [x] using congrFun h j
  · intro S
    constructor
    · rintro ⟨x, h, g⟩
      obtain ⟨y, rfl⟩ := L.surjective x
      exact ⟨y, fun i hi => (vanish y i).mp (h i hi),
        fun i hi hs => (pos y i).mp (g i hi hs)⟩
    · rintro ⟨x, h, g⟩
      exact ⟨L x, fun i hi => (vanish x i).mpr (h i hi),
        fun i hi hs => (pos x i).mpr (g i hi hs)⟩

#print axioms transform
end Graviterra.Sweep
end

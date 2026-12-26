module
public import TetraStereo.AsymptoticLeading
public import TetraStereo.CostRealization
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}


theorem shear (A : Matrix I I ℝ) (k : I) (f : I → ℝ) (h : f k = 0) :
    (of fun i j => A i j + f j * A i k).det = A.det := by
  let B (S : Finset I) : Matrix I I ℝ :=
    of fun i j => A i j + (if j ∈ S then f j else 0) * A i k
  have e (S : Finset I) : (B S).det = A.det := by
    induction S using Finset.induction_on with
    | empty => simp [B];rfl
    | @insert j S no ih =>
      by_cases a : j = k
      · subst j
        have q : B (insert k S) = B S := by
          ext i j;by_cases e : j = k <;> simp [B,e,h]
        rw [q];exact ih
      have q : B (insert j S) =
          updateCol (B S) j (fun i => B S i j + f j • B S i k) := by
        ext i l
        by_cases hj : l = j
        · subst l;simp [B,h,no]
        rw [updateCol_ne hj];simp [B,hj]
      rw [q,det_updateCol_add_smul_self _ a,ih]
  simpa [B] using e univ

theorem column_volume (A : Matrix I I ℝ) (k : I) {T E : ℝ}
    (hp : 0 ≤ E) (_hw : 0 ≤ T) (big : ∀ i, |A i k| ≤ T)
    (tiny : ∀ i j, j ≠ k → |A i j| ≤ E) :
    |A.det| ≤ Fintype.card (Equiv.Perm I) * (E^(Fintype.card I-1)*T) := by
  rw [det_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun σ _ => ?_
  rw [Units.smul_def,zsmul_eq_mul,abs_mul,← Int.cast_abs, Equiv.Perm.sign_abs,
    Int.cast_one,one_mul,Finset.abs_prod,← prod_erase_mul _ _ (mem_univ k)]
  apply mul_le_mul _ (big _) (abs_nonneg _) (by positivity)
  have e := prod_le_prod₀ (s := univ.erase k) (f := fun j => |A (σ j) j|)
    (g := fun _ => E) (fun _ _ => abs_nonneg _) (fun j hj => tiny _ _ (mem_erase.mp hj).1)
  simpa [card_erase_of_mem] using e

theorem thin [Nonempty I] (A : Matrix I I ℝ) (y : I → ℝ) (hy : ∀ i, 0 < y i) (t : ℝ)
    {T E : ℝ} (hp : 0 ≤ E) (_hw : 0 ≤ T) (big : ∀ i j, |A i j| ≤ T)
    (tiny : ∀ i j, |A i j-t*y i*y j| ≤ E) :
    |A.det| ≤ Fintype.card (Equiv.Perm I) * ((2*E)^(Fintype.card I-1)*T) := by
  obtain ⟨k,_,mx⟩ := exists_max_image univ y univ_nonempty
  let f (j : I) := if j = k then 0 else -(y j / y k)
  have fk : f k = 0 := by simp [f]
  rw [← shear A k f fk]
  apply column_volume _ k (E:=2*E) (by positivity) _hw (fun i => by simpa [fk] using big i k)
  intro i j h
  let z := y j / y k
  have zp : 0 ≤ z := div_nonneg (hy j).le (hy k).le
  have zu : z ≤ 1 := (div_le_one (hy k)).mpr (mx j (mem_univ j))
  have eq : A i j + f j*A i k =
      (A i j - t*y i*y j) - z*(A i k - t*y i*y k) := by
    unfold z f;rw [ite_eq_right h];field_simp [(hy k).ne'];ring
  rw [of_apply,eq,two_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg zp]
  exact add_le_add (tiny _ _) ((mul_le_of_le_one_left (abs_nonneg _) zu).trans (tiny _ _))


end Graviterra.Cost

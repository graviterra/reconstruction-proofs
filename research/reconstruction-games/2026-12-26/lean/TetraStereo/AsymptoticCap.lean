module
public import TetraStereo.AsymptoticLeading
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
/-- An explicit LP certificate bounding the inactive counts and residual
lattice image. The size is fixed before solving the program. -/
def Cap (A : I → J → ℝ) (B : ℝ) (M : ℕ) :=
  ∃ p : I → ℝ, (∀ i, 1 ≤ p i) ∧ (∀ j, (used A j → (∑ i, p i*A i j) = 0) ∧
       (¬used A j → (∑ i, p i*A i j) ≤ -1)) ∧
    (let D := (∑ i, p i)*B
     B+D+size A*D ≤ M)

theorem cap_eventual (A : I → J → ℝ) (h : Inert A) (B : ℝ) :
    ∀ᶠ M : ℕ in atTop, Cap A B M := by
  obtain ⟨p,hp,hg⟩ := strict_multipliers A h
  let D := (∑ i, p i)*B
  obtain ⟨m,h⟩ := exists_nat_gt (B+D+size A*D)
  filter_upwards [eventually_ge_atTop m] with M le
  exact ⟨p,hp,hg,h.le.trans (Nat.cast_le.mpr le)⟩

theorem Cap.sound {A : I → J → ℝ} {B : ℝ} (h : Cap A B M) (hb : 0 ≤ B) :
    ∀ (x : J → ℕ) (b : I → ℝ), (∀ i, -B ≤ b i) →
    (∀ i, b i ≤ evalR A (fun j => (x j:ℝ)) i) → Fit A M b := by
  obtain ⟨p,hp,hg,hM⟩ := h
  have p0 (i) := zero_le_one.trans (hp i)
  let D := (∑ i, p i)*B
  change B+D+size A*D ≤ M at hM
  have hd : 0 ≤ D := mul_nonneg (sum_nonneg fun i _ => p0 i) hb
  have hs : 0 ≤ size A := zero_le_one.trans (size_one A)
  intro x b hB hw
  let n (j) := if used A j then 0 else x j
  let y j := (x j:ℝ)
  let z j := (n j:ℝ)
  let v j := ∑ i, p i * A i j
  have le (j) : v j * y j ≤ -z j := by
    unfold v y z n
    by_cases h : used A j
    · simp [h,(hg j).1 h]
    simpa [h] using mul_le_mul_of_nonneg_right ((hg j).2 h) (Nat.cast_nonneg (α:=ℝ) (x j))
  have e : (∑ i, p i * evalR A y i) ≤ -(∑ j, z j) := by
    rw [weighted,←sum_neg_distrib]
    exact sum_le_sum (fun j _ => le j)
  have nn : 0 ≤ ∑ j, z j := sum_nonneg fun j _ => Nat.cast_nonneg _
  have l (i) := (hB i).trans (hw i)
  have lower : -D ≤ ∑ i, p i * evalR A y i := by
    unfold D
    rw [←mul_neg,sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (l i) (p0 i)
  have bd (j) : z j ≤ D := (single_le_sum (f:=z) (fun _ _ => Nat.cast_nonneg _) (mem_univ j)).trans
    (by linarith)
  have b1 (i) : |evalR A y i| ≤ B+D := by
    have t (k) : 0 ≤ B + evalR A y k := by linarith [l k]
    have s := single_le_sum (s:=univ) (f:=fun k => p k*(B+evalR A y k))
      (fun k _ => mul_nonneg (p0 k) (t k)) (mem_univ i)
    simp only [mul_add,sum_add_distrib,←sum_mul] at s
    have u := le_mul_of_one_le_left (t i) (hp i)
    unfold D at *
    exact abs_le.mpr (by constructor <;> linarith [l i])
  let a := evalR (core A) y
  have eq (i) : a i + evalR A z i = evalR A y i := by
    unfold a evalR
    rw [←sum_add_distrib]
    exact sum_congr rfl fun j _ => by
      by_cases hj : used A j <;> simp [core,y,z,n,hj]
  refine ⟨z,fun j => ⟨n j,?_,rfl⟩,a,⟨fun i => ?_,subset_closure
    ⟨fun j => (x j:ℤ),by simp [a,y]⟩⟩,fun i => (hw i).trans (eq i).ge⟩
  · have : z j ≤ M := by linarith [bd j,mul_nonneg hs hd]
    unfold z at this
    exact_mod_cast this
  · have b2 : |evalR A z i| ≤ size A*D := by
      simpa using growth A z zero_le_one hd (fun j => by
        rw [mul_one,abs_of_nonneg (show 0 ≤ z j from Nat.cast_nonneg _)]
        exact bd j) i
    rw [show a i = evalR A y i - evalR A z i by linarith [eq i]]
    exact (abs_sub _ _).trans ((add_le_add (b1 i) b2).trans hM)



end Graviterra.Capped.Peel

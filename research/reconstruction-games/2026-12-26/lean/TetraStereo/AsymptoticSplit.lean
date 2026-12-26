module
public import TetraStereo.AsymptoticEnumeration
public import TetraStereo.AsymptoticDual
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Transfer
variable {I J : Type} [Fintype I] [Fintype J]


def Inert (A : I → J → ℝ) :=
  ∀ x : J → ℝ, (∀ j, 0 ≤ x j) → (∀ i, 0 ≤ evalR A x i) → evalR A x = 0

def used (A : I → J → ℝ) (j : J) :=
  ∃ x : J → ℝ, (∀ k, 0 ≤ x k) ∧ evalR A x = 0 ∧ 0 < x j

def core (A : I → J → ℝ) (i : I) (j : J) := if used A j then A i j else 0

def mask (A : I → J → ℝ) (x : J → ℝ) (j : J) := if used A j then x j else 0

omit [Fintype I] in
theorem eval_flip (A : I → J → ℝ) (x) (i) :
    evalR A x i = ∑ j, x j * A i j := by simp [evalR,mul_comm]

omit [Fintype I] in
theorem mask_eval (A : I → J → ℝ) (x) : evalR A (mask A x) = evalR (core A) x := by
  ext i
  simp [mask,evalR,core,ite_mul,mul_ite]

omit [Fintype I] in
theorem mask_fix {A : I → J → ℝ} {x : J → ℝ} (hx : ∀ j, 0 ≤ x j)
    (hz : evalR A x = 0) : mask A x = x := by
  ext j
  unfold mask
  split
  · rfl
  next h => exact (hx j).antisymm (le_of_not_gt fun hp => h ⟨x,hx,hz,hp⟩)

omit [Fintype I] in
theorem core_kernel (A : I → J → ℝ) :
    ∃ x, (∀ j, 0 < x j) ∧ evalR (core A) x = 0 := by
  have each (j : J) : ∃ x : J → ℝ, (∀ i, 0 ≤ x i) ∧ evalR (core A) x = 0 ∧ 0 < x j := by
    by_cases h : used A j
    · obtain ⟨x,hx,hz,hj⟩ := h
      exact ⟨x,hx,by rw [←mask_eval,mask_fix hx hz,hz],hj⟩
    refine ⟨fun i => if i = j then 1 else 0,fun i => ?_,?_,by simp⟩
    · dsimp; split <;> norm_num
    ext i;simp [evalR,core,mul_ite,h]
  choose x hx hz hj using each
  refine ⟨fun j => ∑ k, x k j,fun j => sum_pos' (fun k _ => hx k j)
    ⟨j,mem_univ _,hj j⟩,?_⟩
  ext i
  simp only [evalR,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun k _ => congrFun (hz k) i)

theorem strict_multipliers (A : I → J → ℝ) (h : Inert A) :
    ∃ p : I → ℝ, (∀ i, 1 ≤ p i) ∧ ∀ j, (used A j → (∑ i, p i * A i j) = 0) ∧
       (¬used A j → (∑ i, p i * A i j) ≤ -1) := by
  have inh (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hw : ∀ i, 0 ≤ ∑ j, x j * A i j) :
      evalR A x = 0 := h x hx (fun i => by rw [eval_flip];exact hw i)
  obtain ⟨p,hp,hw⟩ := Eliminate.strict_dual (fun j i => A i j)
    (fun x hx hw i => by rw [←eval_flip,inh x hx hw];exact le_rfl)
  refine ⟨p,hp,fun j => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,hz,hu⟩
    exact (hw j).1 ⟨x,hx,fun i => by rw [←eval_flip,hz];exact le_rfl,hu⟩
  intro no
  exact (hw j).2 fun ⟨x,hx,hg,hp⟩ => no ⟨x,hx,inh x hx hg,hp⟩

theorem weighted (A : I → J → ℝ) (x : J → ℝ) (p : I → ℝ) :
    ∑ i, p i * evalR A x i = ∑ j, (∑ i, p i * A i j) * x j := by
  simp only [evalR,mul_sum,sum_mul,mul_assoc];rw [sum_comm]

def Fit (A : I → J → ℝ) (M : ℕ) (b : I → ℝ) :=
  ∃ (n : J → ℝ), (∀ j, ∃ k : ℕ, k ≤ M ∧ n j = k) ∧
    ∃ a : I → ℝ, ((∀ i, |a i| ≤ M) ∧ a ∈ closure (lattice (core A))) ∧
    ∀ i, b i ≤ a i + evalR A n i
end Graviterra.Transfer

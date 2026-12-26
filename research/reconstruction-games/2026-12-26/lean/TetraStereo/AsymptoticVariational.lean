module
public import TetraStereo.AsymptoticRepair
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable [Fintype I] {v : J → ℝ}

/-- Unbounded variational problem with Euclidean downward closures.
The support restriction and admissibility force charged vectors onto the
columns whose last touched row is in the current layer. -/
def Variational (P N : J → Set I) (r : ℝ) : ℕ → Set I → (J → ℝ) → Prop
  | 0, S, y => IntegralCounts y ∧ Wins P N r S y ∧
      (∀ j, 0 < y j → ∃ i ∈ S, active P N i j)
  | n+1, S, y => OK P N r S y ∧ (∀ j, 0 < y j → ∃ i ∈ S, active P N i j) ∧
    ∃ v, Variational P N r n (rest P N r S) v ∧
      demand P N r S n y v ∈ closure (Down (whole P N r S) n)

omit [Fintype I] in
theorem Variational.nn (h : Variational P N r n S y) : ∀ j, 0 ≤ y j := by
  cases n with
  | zero => rw [Variational] at h;exact h.2.1.1
  | succ n => rw [Variational] at h;exact h.1.1

omit [Fintype I] in
theorem Correct.mono {A : I → J → ℝ} {b : I → ℝ} {m : ℕ} (h : Correct A m n b)
    (le : m ≤ M) : Correct A M n b := by
  unfold Correct at *
  split_ifs at h ⊢;exact fit_mono le h;exact h

theorem Variational.capped (ha : IsAlgebraic ℚ r) (h : Variational P N r n S y) :
    ∀ᶠ M : ℕ in atTop, Profile P N r M 0 n S y := by
  induction n generalizing S y with
  | zero =>
    rw [Variational] at h
    choose k eq using h.1
    filter_upwards [eventually_ge_atTop (∑ j, k j)] with M hm
    rw [Profile,sub_zero]
    exact ⟨fun j => ⟨k j,(single_le_sum (fun j _ => Nat.zero_le (k j))
      (mem_univ j)).trans hm,eq j⟩,h.2.1.2⟩
  | succ n ih =>
    rw [Variational] at h
    obtain ⟨ok,_,v,hv,cl⟩ := h
    obtain ⟨m,corr⟩ := forget_free ha cl
    filter_upwards [ih hv,eventually_ge_atTop m] with M hp le
    rw [Profile,sub_zero]
    exact ⟨ok.1,ok.2,v,hv.nn,hp,corr.mono le⟩

def clip (P N : J → Set I) (S : Set I) (x : J → ℝ) (j : J) := x j * hit P N S j

omit [Fintype I] [Fintype J] in
theorem support_clip (j : J) (hp : 0 < clip P N S x j) : ∃ i ∈ S, active P N i j := by
  by_contra no;simp [clip,hit,no] at hp

omit [Fintype I] [Fintype J] in
theorem clip_nn (nn : ∀ j, 0 ≤ x j) (j : J) : 0 ≤ clip P N S x j :=
  mul_nonneg (nn j) (by unfold hit;split <;> norm_num)

omit [Fintype I] in
theorem score_clip (hi : i ∈ S) :
    score P N r (clip P N S x) i = score P N r x i ∧
      evalR (drain P N) (clip P N S x) i = evalR (drain P N) x i := by
  rw [eval_flip,eval_flip]
  constructor <;> refine sum_congr rfl fun j _ => ?_ <;>
    by_cases h : ∃ i ∈ S, active P N i j
  · simp [clip,hit,h]
  · have a : i ∉ P j := fun p => h ⟨i,hi,.inl p⟩
    have b : i ∉ N j := fun p => h ⟨i,hi,.inr p⟩
    simp [rowGap,a,b]
  · simp [clip,hit,h]
  have a : i ∉ P j := fun p => h ⟨i,hi,.inl p⟩
  have b : i ∉ N j := fun p => h ⟨i,hi,.inr p⟩
  simp [drain,a,b]


end Graviterra.Capped.Peel

module
public import TetraStereo.Polar
public import Mathlib.Topology.Order.Compact

/-!
# Graviterra · Enclosing the downward hull by its polar vertices
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A strictly lower translation gives a compact polar. A linear functional
on it has an extreme maximizer. To see this without any polytope
representation theorem, maximize the sum of squares on the maximizing
face. Strict convexity rules out every nontrivial decomposition.
-/
@[expose] public section
noncomputable section
namespace Graviterra.Facets.Polar
open Finset Capacity
open scoped Classical
variable {D : Type} [Fintype D] {A : Finset (D → ℝ)} {E : Finset (D → ℕ)}
  {H : (D → ℕ) → ℝ} {z : D → ℝ}

lemma enclose_slack (data : covers H Set.univ A) (below : ∀ a ∈ A, ∀ j, z j < a j)
    (p : D → ℕ) (hp : p ≠ 0) : eval z p < H p := by
  obtain ⟨a,ha,_⟩ := data.2 0 trivial
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
  exact (ev_strict (fun i => (below a ha i).le) (below a ha j) (Nat.pos_of_ne_zero hj)).trans_le
    (data.1 a ha p trivial)

private lemma pair_cont (x : D → ℝ) : Continuous (pair x) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

lemma dual_compact (ne : A.Nonempty) (below : ∀ a ∈ A, ∀ j, z j < a j) :
    IsCompact (dual A z) := by
  obtain ⟨a,ha⟩ := ne
  let top := fun j => 1 / (a j - z j)
  have closed : IsClosed (dual A z) := by
    obtain ⟨b,G,eq⟩ := inequalities A z
    have h : dual A z = ⋂ i, {y | pair (b i) y ≤ G i} := by
      rw [eq]
      ext y
      simp [pair]
    rw [h]
    exact isClosed_iInter fun i => isClosed_le (pair_cont _) continuous_const
  apply (isCompact_Icc (a := (0 : D → ℝ)) (b := top)).of_isClosed_subset closed
  intro y hy
  refine ⟨hy.1,fun j => ?_⟩
  apply (le_div_iff₀ (sub_pos.mpr (below a ha j))).mpr
  rw [mul_comm]
  exact (single_le_sum (f := fun i => (a i - z i) * y i)
    (fun i _ => mul_nonneg (sub_nonneg.mpr (below a ha i).le) (hy.1 i)) (mem_univ j)).trans
      (hy.2 _ ha)

private lemma squares_strict (u v : D → ℝ) (ne : u ≠ v) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ab : a+b = 1) :
    (∑ j, (a * u j + b * v j)^2) < a * (∑ j, (u j)^2) + b * (∑ j, (v j)^2) := by
  have eq (j) : a*(u j)^2 + b*(v j)^2 - (a * u j + b * v j)^2 = a*b*(u j-v j)^2 := by
    rw [show b = 1-a by linarith]
    ring
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_lt_sum
  · intro j _
    apply sub_nonneg.mp
    rw [eq]
    exact mul_nonneg (mul_pos ha hb).le (sq_nonneg _)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  refine ⟨j,mem_univ j,sub_pos.mp ?_⟩
  rw [eq]
  exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))

theorem extreme_max {P : Set (D → ℝ)} (compact : IsCompact P) (ne : P.Nonempty)
    (x : D → ℝ) : ∃ y ∈ P.extremePoints ℝ, ∀ u ∈ P, pair x u ≤ pair x y := by
  obtain ⟨m,hm,hmax⟩ := compact.exists_isMaxOn ne (pair_cont x).continuousOn
  let S := P ∩ {y | pair x m ≤ pair x y}
  have s : IsCompact S := compact.inter_right (isClosed_le continuous_const (pair_cont x))
  let norm (y : D → ℝ) := ∑ j, (y j)^2
  have cont : Continuous norm :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
  obtain ⟨y,hy,high⟩ := s.exists_isMaxOn ⟨m,hm,show pair x m ≤ pair x m from le_rfl⟩ cont.continuousOn
  refine ⟨y,⟨hy.1,?_⟩,fun _ h => (hmax h).trans hy.2⟩
  rintro u hu v hv ⟨a,b,ha,hb,ab,rfl⟩
  have eq : pair x (a • u + b • v) = a * pair x u + b * pair x v := by
    simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have up := hmax hu
  have vp := hmax hv
  have above : pair x m ≤ a * pair x u + b * pair x v := hy.2.trans_eq eq
  have mid : a * pair x m + b * pair x m = pair x m := by rw [← add_mul,ab,one_mul]
  have us : u ∈ S := by
    refine ⟨hu,?_⟩
    change pair x m ≤ pair x u
    by_contra! h
    linarith only [mid,above,mul_lt_mul_of_pos_left h ha,mul_le_mul_of_nonneg_left vp hb.le]
  have vs : v ∈ S := by
    refine ⟨hv,?_⟩
    change pair x m ≤ pair x v
    by_contra! h
    linarith only [mid,above,mul_lt_mul_of_pos_left h hb,mul_le_mul_of_nonneg_left up ha.le]
  have same : u = v := by
    by_contra diff
    have sq : norm (a • u + b • v) < a * norm u + b * norm v :=
      squares_strict u v diff ha hb ab
    have bound := add_le_add (mul_le_mul_of_nonneg_left (high us) ha.le)
      (mul_le_mul_of_nonneg_left (high vs) hb.le)
    rw [← add_mul,ab,one_mul] at bound
    exact sq.not_ge bound
  rw [same,← add_smul,ab,one_smul]

theorem enclose (data : covers H Set.univ A) (below : ∀ a ∈ A, ∀ j, z j < a j)
    (all : (dual A z).extremePoints ℝ ⊆ insert 0 (scaled H z '' (E : Set (D → ℕ)))) :
    CompletePanel H E := by
  obtain ⟨a,ha,_⟩ := data.2 0 trivial
  intro x hx p
  by_cases h : p = 0
  · subst p
    simpa [eval] using data.1 a ha 0 trivial
  have compact := dual_compact ⟨a,ha⟩ below
  obtain ⟨y,hy,high⟩ := extreme_max compact ⟨_,(origin A z).1⟩ (x-z)
  have b : pair (x-z) y ≤ 1 := by
    rcases all hy with rfl|⟨w,hw,rfl⟩
    · simp [pair]
    by_cases w0 : w = 0
    · simp [w0,pair,scaled]
    rw [scaled_pair,div_le_one (sub_pos.mpr (enclose_slack data below w w0))]
    exact sub_le_sub (hx w hw) le_rfl
  have slack := enclose_slack data below p h
  have l := (high _ (in_dual data slack)).trans b
  rw [scaled_pair,div_le_one (sub_pos.mpr slack)] at l
  linarith only [l]

#print axioms enclose
end Graviterra.Facets.Polar
end

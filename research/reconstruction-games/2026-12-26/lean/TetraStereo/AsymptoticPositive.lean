module
public import TetraStereo.AsymptoticCorrection
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Transfer
variable {I J : Type} [Fintype I] [Fintype J]

private theorem positive_min (w : J → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ j, m ≤ w j ∧ w j ≤ M := by
  rcases isEmpty_or_nonempty J with h|h
  · exact ⟨1,1,one_pos,one_pos,fun j => isEmptyElim j⟩
  obtain ⟨a,_,ha⟩ := univ.exists_min_image w univ_nonempty
  obtain ⟨b,_,hb⟩ := univ.exists_max_image w univ_nonempty
  exact ⟨w a,w b,hw _,hw _,fun j => ⟨ha _ (mem_univ _),hb _ (mem_univ _)⟩⟩

/-- The same approximation exponent as for signed coefficients, with all
coordinates exceeding any prescribed lower cutoff in the presence of a
strictly positive kernel vector. -/
theorem positive_uniform (r : ℝ) (h : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯)
    (w : J → ℝ) (hw : ∀ j, 0 < w j) (hAw : evalR (fun i j => (A i j:ℝ)) w = 0)
    (B L : ℝ) (hp : 0 ≤ B) (hl : 0 ≤ L) :
    let U i j := (A i j:ℝ)
    let k := (minpoly ℚ r).natDegree - 1
    ∃ C : ℝ, 0 < C ∧ ∀ b, b ∈ closure (lattice U) →
      (∀ i, |b i| ≤ B) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ n : J → ℕ, (∀ j, L ≤ (n j:ℝ) * ε^k ∧ (n j:ℝ)*ε^k ≤ C) ∧
        ∀ i, |b i - evalR U (fun j => (n j:ℝ)) i| ≤ ε := by
  intro U k
  obtain ⟨m,M,hm,hM,bd⟩ := positive_min w hw
  obtain ⟨C,hC,ap⟩ := positive_correction r h A B hp
  let s := (L + C)/m
  have hs : 0 < s := by unfold s; positivity
  refine ⟨s*M+C,by positivity,fun b hb hb' ε he he' => ?_⟩
  let u (j : J) := (s/ε^k)*w j
  have hu : evalR U u = 0 := by
    ext i
    simp only [evalR,u,mul_left_comm (U i _) (s/ε^k),←mul_sum]
    change s/ε^k * evalR U w i = _
    rw [show evalR U w = 0 from hAw];simp
  have eq (j) : u j * ε^k = s*w j := by unfold u;field_simp
  have hmin (j) : L+C ≤ u j * ε^k := by
    rw [eq]
    exact (div_mul_cancel₀ _ hm.ne').symm.le.trans (mul_le_mul_of_nonneg_left (bd j).1 hs.le)
  obtain ⟨n,hn,hv⟩ := ap b hb hb' ε he he' u hu
    (fun j => (le_add_of_nonneg_left hl).trans (hmin j))
  refine ⟨n,fun j => ?_,hv⟩
  have hh := hn j
  rw [←abs_of_pos (pow_pos he k),←abs_mul,sub_mul] at hh
  have hmax : u j * ε^k ≤ s*M := (eq _).le.trans (mul_le_mul_of_nonneg_left (bd j).2 hs.le)
  constructor <;> linarith [hmin j,(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem positive_closure (r : ℝ) (h : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯)
    (w : J → ℝ) (hw : ∀ j, 0 < w j) (hAw : evalR (fun i j => (A i j:ℝ)) w = 0) :
    let U i j := (A i j:ℝ)
    closure (naturalImage U) = closure (lattice U) := by
  intro U
  apply Set.Subset.antisymm
  · apply closure_mono
    rintro _ ⟨n,rfl⟩
    exact ⟨fun j => (n j:ℤ),by simp⟩
  intro b hb
  let B := ∑ i, |b i|
  obtain ⟨_,_,ap⟩ := positive_uniform r h A w hw hAw B 0
    (sum_nonneg fun _ _ => abs_nonneg _) le_rfl
  have bd (i) : |b i| ≤ B := single_le_sum (f:=fun i => |b i|) (fun _ _ => abs_nonneg _) (mem_univ _)
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨n,_,hn⟩ := ap b hb bd _ (lt_min (half_pos he) one_pos) (min_le_right _ _)
  refine ⟨_,⟨n,rfl⟩,(dist_pi_lt_iff he).mpr fun i => ?_⟩
  rw [Real.dist_eq]
  exact (hn i).trans_lt ((min_le_left _ _).trans_lt (half_lt_self he))

end Graviterra.Transfer

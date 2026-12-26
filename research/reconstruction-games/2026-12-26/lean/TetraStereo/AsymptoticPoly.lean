module
public import TetraStereo.AsymptoticStep
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Eliminate
variable {I J : Type} [Fintype I] [Fintype J]


def possible (A : J → I → ℝ) (b : I → ℝ) :=
  ∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j, x j * A j i

variable {K : IntermediateField ℚ ℝ}

theorem pivot_field {a : I → ℝ} {F : Finset (I → ℝ)} (ha : ∀ i, a i ∈ K)
    (hf : ∀ u ∈ F, ∀ i, u i ∈ K) : ∀ u ∈ eliminate a F, ∀ i, u i ∈ K := by
  intro z hz i
  rcases mem_union.mp hz with hu|hu
  · exact hf z (mem_filter.mp hu).1 i
  obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hu
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  have h := hf u (mem_filter.mp hu).1
  have e := hf v (mem_filter.mp hv).1
  exact sub_mem (mul_mem (sum_mem fun j _ => mul_mem (e j) (ha j)) (h i))
    (mul_mem (sum_mem fun j _ => mul_mem (h j) (ha j)) (e i))

omit [Fintype J] in
theorem eliminate_all (A : J → I → ℝ) (h : ∀ j i, A j i ∈ K) (s : Finset J) :
    ∃ F : Finset (I → ℝ), (∀ u ∈ F, ∀ i, u i ∈ K) ∧ ∀ b : I → ℝ,
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ ∑ j ∈ s, x j * A j i) ↔
      ∀ u ∈ F, u ⬝ᵥ b ≤ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    let e (i j : I) := if j = i then (1:ℝ) else 0
    refine ⟨univ.image e,?_,?_⟩
    · intro u hu i
      obtain ⟨k,_,rfl⟩ := mem_image.mp hu
      unfold e;split <;> simp
    intro b
    have eq (i) : e i ⬝ᵥ b = b i := by simp [e,dotProduct,ite_mul]
    simp only [sum_empty,forall_mem_image,mem_univ,forall_true_left,eq]
    exact ⟨fun ⟨_,_,h⟩ => h,fun hb => ⟨0,fun _ => le_rfl,hb⟩⟩
  | @insert a s no ih =>
    obtain ⟨F,hf,H⟩ := ih
    refine ⟨eliminate (A a) F,pivot_field (h a) hf,fun b => ?_⟩
    rw [←project]
    constructor
    · rintro ⟨x,hx,hb⟩
      refine ⟨x a,hx a,(H _).mp ⟨x,hx,fun i => ?_⟩⟩
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_le_iff_le_add',←sum_insert no (f:=fun j => x j * A j i)]
      exact hb i
    rintro ⟨t,ht,hw⟩
    obtain ⟨x,hx,hb⟩ := (H _).mpr hw
    let y (j) := if j = a then t else x j
    refine ⟨y,fun j => by unfold y;split;exact ht;exact hx j,fun i => ?_⟩
    have eq : ∑ j ∈ s, y j * A j i = ∑ j ∈ s, x j * A j i := by
      refine sum_congr rfl fun j hj => ?_
      simp [y,show j ≠ a from fun e => no (e ▸ hj)]
    rw [sum_insert no,eq,show y a = t by simp [y]]
    exact sub_le_iff_le_add'.mp (hb i)

/-- One finite system of exact tests for every right side. -/
theorem project_all (A : J → I → ℝ) (h : ∀ j i, A j i ∈ K) :
    ∃ F : Finset (I → ℝ), (∀ u ∈ F, ∀ i, u i ∈ K) ∧ ∀ b,
    possible A b ↔ ∀ u ∈ F, u ⬝ᵥ b ≤ 0 := eliminate_all A h univ

theorem closed_possible (A : J → I → ℝ) : IsClosed {b | possible A b} := by
  obtain ⟨F,_,hf⟩ := project_all (K:=⊤) A (fun _ _ => trivial)
  simp only [hf,Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
      continuous_const

end Graviterra.Eliminate

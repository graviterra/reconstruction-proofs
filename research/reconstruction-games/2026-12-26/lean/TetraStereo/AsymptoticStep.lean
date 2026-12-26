module
public import TetraStereo.GameField
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Eliminate
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem step (s : Finset I) (a b : I → ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ ∀ i ∈ s, b i ≤ t * a i) ↔
    (∀ i ∈ s, a i ≤ 0 → b i ≤ 0) ∧
    (∀ i ∈ s, ∀ j ∈ s, a i < 0 → 0 < a j → a j * b i - a i * b j ≤ 0) := by
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨fun i hi ha => (h i hi).trans (mul_nonpos_of_nonneg_of_nonpos ht ha),?_⟩
    intro i hi j hj neg pos
    linarith [mul_le_mul_of_nonneg_left (h i hi) pos.le,
      mul_le_mul_of_nonpos_left (h j hj) neg.le]
  rintro ⟨h0,h1⟩
  let T := s.filter (fun i => 0 < b i)
  rcases T.eq_empty_or_nonempty with hem|hne
  · refine ⟨0,le_rfl,fun i hi => ?_⟩
    rw [zero_mul]
    exact le_of_not_gt fun pos => notMem_empty i
      (hem ▸ (show i ∈ T from mem_filter.mpr ⟨hi,pos⟩))
  obtain ⟨j,hj,hmax⟩ := T.exists_max_image (fun i => b i/a i) hne
  obtain ⟨hj',hp⟩ := mem_filter.mp hj
  have pos : 0 < a j := lt_of_not_ge fun ha => hp.not_ge (h0 j hj' ha)
  refine ⟨b j/a j,(div_pos hp pos).le,fun i hi => ?_⟩
  rcases lt_trichotomy (a i) 0 with neg|eq|p
  · rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith [h1 i hi j hj' neg pos]
  · rw [eq,mul_zero]
    exact h0 i hi eq.le
  rcases le_or_gt (b i) 0 with h|h
  · exact h.trans (mul_pos (div_pos hp pos) p).le
  exact (div_le_iff₀ p).mp (hmax i (mem_filter.mpr ⟨hi,h⟩))

def pivot (a u v : I → ℝ) := (v ⬝ᵥ a) • u - (u ⬝ᵥ a) • v

def eliminate (a : I → ℝ) (F : Finset (I → ℝ)) :=
  F.filter (fun u => u ⬝ᵥ a ≤ 0) ∪
   (((F.filter (fun u => u ⬝ᵥ a < 0)) ×ˢ (F.filter (fun u => 0 < u ⬝ᵥ a))).image
    (fun p => pivot a p.1 p.2))

theorem project (a b : I → ℝ) (F : Finset (I → ℝ)) :
    (∃ t : ℝ, 0 ≤ t ∧ ∀ u ∈ F, u ⬝ᵥ (b - t • a) ≤ 0) ↔
    ∀ u ∈ eliminate a F, u ⬝ᵥ b ≤ 0 := by
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonpos]
  rw [step F (fun u => u ⬝ᵥ a) (fun u => u ⬝ᵥ b)]
  have e (u v) : pivot a u v ⬝ᵥ b = v ⬝ᵥ a * (u ⬝ᵥ b) - u ⬝ᵥ a * (v ⬝ᵥ b) := by
    rw [pivot,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  constructor
  · rintro ⟨h,h'⟩ z hz
    rcases mem_union.mp hz with hv | hv
    · exact h _ (mem_filter.mp hv).1 (mem_filter.mp hv).2
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hv
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    exact (e u v).le.trans (h' _ (mem_filter.mp hu).1 _ (mem_filter.mp hv).1
      (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  intro h
  refine ⟨fun u hu hp => h u (mem_union_left _ (mem_filter.mpr ⟨hu,hp⟩)),?_⟩
  intro u hu v hv hn hp
  rw [← e]
  exact h _ (mem_union_right _ (mem_image.mpr ⟨(u,v),mem_product.mpr
    ⟨mem_filter.mpr ⟨hu,hn⟩,mem_filter.mpr ⟨hv,hp⟩⟩,rfl⟩))

end Graviterra.Eliminate

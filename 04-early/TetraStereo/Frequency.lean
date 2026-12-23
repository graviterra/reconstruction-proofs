module
public import TetraStereo.Affine
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

/-!
# Graviterra · The discrete Helly problem in normalized coordinates
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

def frequency (x : Word D N) : D → ℝ := (cost x.val : ℝ)⁻¹ • vect x.val

theorem frequency_normalized (x : Word D N) :
    (∀ j, 0 ≤ frequency x j) ∧ ∑ j, frequency x j = 1 := by
  constructor
  · intro j
    simp only [frequency,vect,Pi.smul_apply,smul_eq_mul]
    positivity
  change mass (frequency x) = 1
  rw [frequency,map_smul,mass_vect,smul_eq_mul,inv_mul_cancel₀ (pos_cost x).ne']

omit [Fintype I] in
theorem frequency_score (x : Word D N) (g : I → D → ℝ) (i : I) :
    ∑ j, frequency x j * g i j = avg g i x := by
  simp [frequency,avg,total,vect,div_eq_inv_mul,mul_sum,mul_assoc]

/-- Barycentric emptiness. The only convex combinations on the old grid
are the trivial ones, so this also demands distinct vertices. -/
def EmptyFrequencies (v : I → Word D N) : Prop :=
  ∀ (x : Word D N) (b : I → ℝ), (∀ i, 0 ≤ b i) → ∑ i, b i = 1 →
    ∑ i, b i • frequency (v i) = frequency x →
    ∀ i, 0 < b i → ∀ j, 0 < b j → j = i

theorem normalize_iff (v : I → Word D N) :
    Thin N (fun i => (v i).val) univ ↔ EmptyFrequencies v := by
  constructor
  · intro thin x b hb _ e
    let a := fun i => (cost x.val : ℝ) * (b i * (cost (v i).val : ℝ)⁻¹)
    have ha i : 0 ≤ a i := by
      have := hb i
      unfold a
      positivity
    have ea : ∑ i, a i • vect (v i).val = vect x.val := by
      calc
        _ = (cost x.val : ℝ) • ∑ i, b i • frequency (v i) := by
          simp [a,frequency,smul_sum,mul_smul]
        _ = _ := by rw [e,frequency,smul_inv_smul₀ (pos_cost x).ne']
    have pos i (hi : 0 < b i) : 0 < a i :=
      mul_pos (pos_cost x) (mul_pos hi (inv_pos.mpr (pos_cost (v i))))
    exact fun i hi j hj => (thin x a ha ea i (pos i hi)).2 j (pos j hj)
  intro empty x a ha e
  let b := fun i => (cost x.val : ℝ)⁻¹ * (a i * (cost (v i).val : ℝ))
  have hb i : 0 ≤ b i := by
    have := ha i
    unfold b
    positivity
  have s : ∑ i, b i = 1 := by
    have h := congrArg mass e
    simp only [map_sum,map_smul,mass_vect,smul_eq_mul] at h
    rw [show (∑ i, b i) = (cost x.val : ℝ)⁻¹ * (∑ i, a i * (cost (v i).val : ℝ)) by
      rw [mul_sum],h,inv_mul_cancel₀ (pos_cost x).ne']
  have eb : ∑ i, b i • frequency (v i) = frequency x := by
    unfold frequency
    rw [← e,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [b,mul_smul,smul_inv_smul₀ (pos_cost (v i)).ne']
  have pos i (hi : 0 < a i) : 0 < b i :=
    mul_pos (inv_pos.mpr (pos_cost x)) (mul_pos hi (pos_cost (v i)))
  exact fun i hi => ⟨mem_univ _,fun j hj => empty x b hb s eb i (pos i hi) j (pos j hj)⟩

theorem frequency_hull (v : I → Word D N) (h : EmptyFrequencies v) (x : Word D N) :
    frequency x ∈ convexHull ℝ (Set.range fun i => frequency (v i)) ↔
      ∃ i, frequency (v i) = frequency x := by
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s,w,hw,hs,e⟩
    rw [affineCombination_eq_linear_combination _ _ _ hs] at e
    let b := fun i => if i ∈ s then w i else 0
    have nonneg i : 0 ≤ b i := by unfold b; split; exact hw _ ‹_›; exact le_rfl
    have sb : ∑ i, b i = 1 := by simpa [b,← sum_filter] using hs
    have eb : ∑ i, b i • frequency (v i) = frequency x := by
      simpa [b,ite_smul,← sum_filter] using e
    obtain ⟨i,hi⟩ : ∃ i, 0 < b i := by
      by_contra! bad
      have z : b = 0 := funext fun i => (bad i).antisymm (nonneg i)
      simp [z] at sb
    have zero (j) (hj : j ≠ i) : b j = 0 :=
      le_antisymm (le_of_not_gt fun pos => hj (h x b nonneg sb eb i hi j pos)) (nonneg j)
    rw [sum_eq_single i (fun j _ ne => zero j ne) (by simp)] at sb
    rw [sum_eq_single i (fun j _ ne => by rw [zero j ne,zero_smul]) (by simp),sb,one_smul] at eb
    exact ⟨i,eb⟩
  rintro ⟨i,hi⟩
  exact subset_convexHull ℝ _ ⟨i,hi⟩

theorem frequency_maximum (d N : ℕ) :
    IsGreatest {n | ∃ (I D : Type) (_ : Fintype I) (_ : Fintype D) (v : I → Word D N),
      Fintype.card D = d ∧ Fintype.card I = n ∧ EmptyFrequencies v} (H d N) := by
  constructor
  · obtain ⟨I,D,_,_,g,rfl,he,hg⟩ := maximum_attained d N
    obtain ⟨v,hv⟩ := thin_of_premise g hg
    exact ⟨I,D,inferInstance,inferInstance,v,rfl,he,(normalize_iff v).mp hv⟩
  rintro n ⟨I,D,_,_,v,rfl,rfl,h⟩
  simpa using (hullBound (fun i => (v i).val) univ (fun i => (v i).property.1)
    (fun i _ => (v i).property.2) ((normalize_iff v).mpr h)).1

end Graviterra.Uniform
end

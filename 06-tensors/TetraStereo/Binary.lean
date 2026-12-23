module
public import TetraStereo.Paper

@[expose] public section
/-!
# Graviterra · Independent binary responses and nested projectors
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open Finset MeasureTheory
open scoped Classical
universe trialI
variable {I : Type trialI} [Fintype I] {n : ℕ}

def bitProb (v : Setting I) (p : Projection I) (b : Bool) : ℝ :=
  if b then response v p else 1 - response v p

def outcome (v : Fin n → Setting I) (p : Projection I) (b : Fin n → Bool) : ℝ :=
  ∏ j, bitProb (v j) p (b j)

attribute [local instance 2000] NormedField.toNormedSpace

theorem bit_bounds (v : Setting I) (p : Projection I) (b : Bool) :
    0 ≤ bitProb v p b ∧ bitProb v p b ≤ 1 := by
  have h := response_bounds v p
  cases b <;> simp [bitProb] <;> constructor <;> linarith

theorem response_measurable (v : Setting I) : Measurable (response v) := by
  have e : response v = fun p => ∑ i, ∑ j, (v.val i*v.val j) * entry (i,j) p := by
    ext p
    simp only [response,quad,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [e]
  exact Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _
    (fun j _ => measurable_const.mul (measurable_entry (i,j))))

theorem independent_trials (v : Fin n → Setting I) (p : Projection I)
    (mask : Fin n → Set Bool) :
    (∑ b : Fin n → Bool, if ∀ i, b i ∈ mask i then outcome v p b else 0) =
    ∏ i, ∑ z : Bool, if z ∈ mask i then bitProb (v i) p z else 0 := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : ∀ i, b i ∈ mask i
  · simp [h,outcome]
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

theorem conditional_mass (v : Fin n → Setting I) (p : Projection I) :
    (∀ b, 0 ≤ outcome v p b) ∧ (∑ b, outcome v p b) = 1 := by
  refine ⟨fun b => prod_nonneg (fun j _ => (bit_bounds _ _ _).1),?_⟩
  unfold outcome
  rw [← Fintype.prod_sum]
  apply prod_eq_one
  intro i _
  simp [bitProb]

theorem mixture_mass (μ : Measure (Projection I)) [IsProbabilityMeasure μ]
    (v : Fin n → Setting I) :
    (∀ b, 0 ≤ (∫ p, outcome v p b ∂μ)) ∧ (∑ b, (∫ p, outcome v p b ∂μ)) = 1 := by
  refine ⟨fun b => integral_nonneg (fun p => (conditional_mass v p).1 b),?_⟩
  have int (b : Fin n → Bool) : Integrable (fun p => outcome v p b) μ := by
    let g (j : Fin n) := fun p => bitProb (v j) p (b j)
    have mg (j) : Measurable (g j) := by
      by_cases e : b j = true
      · simpa only [g,bitProb,e,ite_true] using response_measurable (v j)
      simp only [g,bitProb,ite_eq_right e]
      exact (measurable_const.sub (response_measurable (v j)) : Measurable (fun p => 1 - response (v j) p))
    have bd (p) (j) : |g j p| ≤ 1 := by
      have bnd := bit_bounds (v j) p (b j)
      exact (abs_of_nonneg bnd.1).trans_le bnd.2
    have it := integrable_products μ mg bd (fun j : Fin n => j)
    convert it using 1
    ext p
    rw [Finset.prod_apply]
    rfl
  rw [←integral_finsetSum _ (fun b _ => int b)]
  simp only [(fun p => (conditional_mass v p).2)]
  simp

theorem success_iff {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) : moment μ n = moment ν n ↔
      ∀ v : Fin n → Setting I, (∫ p, outcome v p (fun _ => true) ∂μ) = (∫ p, outcome v p (fun _ => true) ∂ν) := by
  simpa only [outcome,bitProb,ite_true] using (observation (μ:=μ) (ν:=ν) n)

theorem recover_trials {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Finset (Projection I)} (sup : ∀ᵐ p ∂μ, p ∈ s) (size : s.card ≤ n)
    (eq : ∀ v : Fin n → Setting I, (∫ p, outcome v p (fun _ => true) ∂μ) = (∫ p, outcome v p (fun _ => true) ∂ν)) :
    μ = ν := by exact recover sup size ((success_iff n).mpr eq)

theorem unit_line {x : I → ℝ} (ne : x ≠ 0) :
    ∃ (v : Setting I) (c : ℝ), v.val = c • x := by
  let r := Real.sqrt (∑ i, x i^2)
  have sq : r^2 = ∑ i, x i^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have nz : r ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide)] at sq
    exact ne (funext fun i => sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sq.symm i (Finset.mem_univ i)))
  refine ⟨⟨r⁻¹ • x,?_⟩,r⁻¹,rfl⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,←Finset.mul_sum,←sq]
  exact inv_mul_cancel₀ (pow_ne_zero _ nz)

theorem nested {μ ν : Measure (Projection I)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (z l h : Projection I) (hz : act z = 0)
    (ne : LinearMap.range (act l) ≠ ⊥)
    (lt : LinearMap.range (act l) < LinearMap.range (act h))
    (sm : ∀ᵐ p ∂μ, p = z ∨ p = l ∨ p = h)
    (sn : ∀ᵐ p ∂ν, p = z ∨ p = l ∨ p = h)
    (eq : moment μ 1 = moment ν 1) : μ = ν := by
  have fixed {q : Projection I} {v : I → ℝ} (mem : v ∈ LinearMap.range (act q)) :
      act q v = v := by
    obtain ⟨w,rfl⟩ := mem
    exact act_idempotent _ _
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨v,hv,nv⟩ := Set.not_subset.mp lt.not_ge
  let b := v - act l v
  have nb : b ≠ 0 := by
    intro e
    exact nv ⟨v,(sub_eq_zero.mp e).symm⟩
  have mb : b ∈ LinearMap.range (act h) :=
    (LinearMap.range (act h)).sub_mem hv (lt.le (LinearMap.mem_range_self _ v))
  have kernel : act l b = 0 := by simp [b,act_idempotent]
  obtain ⟨x,c,xc⟩ := unit_line nu
  obtain ⟨y,d,yd⟩ := unit_line nb
  have zero (w : Setting I) : response w z = 0 := by simp [response_sq,hz]
  have yes (w : Setting I) (q : Projection I) (hw : w.val ∈ LinearMap.range (act q)) :
      response w q = 1 := by rw [response_sq,fixed hw,w.property]
  have xmem : x.val ∈ LinearMap.range (act l) := by rw [xc];exact Submodule.smul_mem _ _ hu
  refine nestedWeights z l h x y ⟨zero x,yes _ _ xmem,yes _ _ (lt.le xmem)⟩
    ⟨zero y,?_,yes y h ?_⟩ sm sn eq
  · simp [response_sq,yd,kernel]
  rw [yd]
  exact Submodule.smul_mem _ _ mb

#print axioms nested
#print axioms recover_trials
end Graviterra.TensorDetection.Law.Projection


module
public import TetraStereo.ConstructionPrescribed
/-! Graviterra • the real-valued exact prescription in physical coordinates. -/
open Matrix Filter Topology Finset Graviterra.Laws
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem physical_sum (f : Vec n ℝ) (u : Index n → ℝ) :
    ∑ i, f (plain 0 i) * u i = f ⬝ᵥ agg (pack 0 u) := by
  simp [dotProduct,Fintype.sum_option,plain,agg,pack,mul_add,sum_add_distrib,add_comm]

theorem contrasting_sum (f : Vec n ℝ) (u : Index n → ℝ)
    (he : -(f ⬝ᵥ agg (pack 0 u)) = pack 0 u none) :
    ∑ i, (f (plain 0 i) + bonus i) * u i = 0 := by
  simp only [add_mul,sum_add_distrib,physical_sum]
  have h : ∑ i, (bonus i:ℝ) * u i = pack 0 u none := by
    simp [Fintype.sum_option,bonus,pack]
    ring
  rw [h,←he,add_neg_cancel]

def buildReal (T : Mat n ℝ) (F G : Vec n ℝ) (l : ℝ) (i j : Index n) :=
  (mask n ℝ*T) (plain 0 i) (plain 0 j) +
  l * (F (plain 0 i) + bonus i) * (G (plain 0 j) + bonus j)

theorem real_entry (T : Mat n ℝ) (F G x y : Vec n ℝ) (l : ℝ) (i j : Index n) :
    buildReal T F G l i j = reward (exposePoint ((mask n ℝ*T,F,G,l),x,y)).1 i j := by
  simp [buildReal,reward,exposePoint,adjust];ring

theorem equal_real (α : ℝ) (T : Mat n ℝ) (F G : Vec n ℝ) (l : ℝ)
    (u v : Index n → ℝ)
    (hr : T *ᵥ agg (pack 0 v) = α • agg (pack 0 v))
    (hl : (agg (pack 0 u) ᵥ* mask n ℝ) ᵥ* T = α • (agg (pack 0 u) ᵥ* mask n ℝ))
    (hf : -(F ⬝ᵥ agg (pack 0 u)) = pack 0 u none) (hg : -(G ⬝ᵥ agg (pack 0 v)) = pack 0 v none) :
    (∀ i, ∑ j, buildReal T F G l i j * v j = α * ∑ j, (physical 0 i j:ℝ) * v j) ∧
    (∀ j, ∑ i, buildReal T F G l i j * u i = α * ∑ i, (physical 0 i j:ℝ) * u i) := by
  have he (i j : Index n) : (physical 0 i j:ℝ) = mask n ℝ (plain 0 i) (plain 0 j) := by
    simp [physical,coarse,mask];split <;> simp
  constructor
  · intro i
    simp only [buildReal,he,add_mul,sum_add_distrib]
    rw [physical_sum,physical_sum]
    simp only [mul_assoc,←mul_sum,contrasting_sum G v hg,mul_zero,add_zero]
    have h := congrArg (fun w => mask n ℝ *ᵥ w) hr
    simp only [Matrix.mulVec_mulVec,Matrix.mulVec_smul] at h
    exact congrFun h (plain 0 i)
  · intro j
    let f := fun i => (mask n ℝ*T) i (plain 0 j)
    let g := fun i => mask n ℝ i (plain 0 j)
    simp only [buildReal,he,add_mul,sum_add_distrib]
    rw [physical_sum f,physical_sum g]
    simp_rw [show ∀ i, l * (F (plain 0 i) + bonus i) * (G (plain 0 j) + bonus j) * u i =
      (l * (G (plain 0 j) + bonus j)) * ((F (plain 0 i) + bonus i) * u i) from fun i => by ring,
      ←mul_sum,contrasting_sum F u hf,mul_zero,add_zero]
    rw [Matrix.vecMul_vecMul] at hl
    rw [dotProduct_comm f,dotProduct_comm g]
    exact congrFun hl (plain 0 j)


theorem prescribed_real (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {u v : Index (n+1) → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    {ρ : ℝ} (hp : 0 < ρ) :
    ∃ (T : Mat (n+1) ℝ) (F G : Vec (n+1) ℝ) (l : ℝ), 0 < l ∧
      (obs T).det ≠ 0 ∧ T * frame T = frame T * cast (companion
        (fun i => -(minpoly ℚ α).coeff i.val)) ∧
      (∀ j, j ≠ 0 → buildReal T F G l (some j) (some j) = 0) ∧
      (∀ i j, |buildReal T F G l i j - α * (physical 0 i j:ℝ)| < ρ) ∧
      (∀ i, ∑ j, buildReal T F G l i j * v j = α * ∑ j, (physical 0 i j:ℝ) * v j) ∧
      (∀ j, ∑ i, buildReal T F G l i j * u i = α * ∑ i, (physical 0 i j:ℝ) * u i) := by
  let X := agg (pack 0 u)
  let Y := agg (pack 0 v)
  let χ := pack 0 u none
  let ψ := pack 0 v none
  let p : Output (n+1) := ((α • mask (n+1) ℝ,0,0,0),X,χ,Y,ψ)
  have hh : ∀ᶠ q in 𝓝 p, ∀ i j, |reward q.1 i j - α * (physical 0 i j : ℝ)| < ρ := by
    simp only [Filter.eventually_all]
    intro i j
    have hc : Continuous (fun q : Output (n+1) => |reward q.1 i j - α * (physical 0 i j : ℝ)|) := by
      simp only [reward];fun_prop
    apply hc.continuousAt.eventually_lt continuousAt_const
    simp [reward,p,physical,mask,coarse]
    split <;> simpa
  obtain ⟨V,hV,hop,hmem⟩ := mem_nhds_iff.mp hh
  obtain ⟨T,F,G,l,hl,ho,hf,hr,hleft,hL,h₁,h₂,hv'⟩ := exact_law α ha hd (aggregate_pos 0 hu)
    (aggregate_pos 0 hv) χ ψ V hop (hop.mem_nhds hmem)
  refine ⟨T,F,G,l,hl,ho,hf,fun j hj => ?_,fun i j => ?_,
    equal_real α T F G l u v hr hleft h₁ h₂⟩
  · simpa [buildReal,plain,bonus,hj,adjust] using hL j j (by simp [mask,hj])
  · rw [real_entry T F G X Y];exact hV hv' i j


module
public import TetraStereo.Transport
@[expose] public section
/-! Graviterra · Transporting the ordinary lattice to simple top coordinates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Adapter
open Matrix Graviterra.EdgeIndex Graviterra.Height Graviterra.Criterion
open Replication.FiniteBudget
open scoped Classical
set_option maxHeartbeats 1200000
variable {A : Edge} {N : ℕ} {w : Fin 14 → Fin 4 → ℕ} {q : Fin 4 → ℕ}


theorem transport_empty (r : Config N w q) (reg : A.det ≠ 0) {u : Point}
    (lu : u ∈ pregrid A)
    (hu : Graviterra.Height.Hull (vertices (contact_set A w) (pull A q)) u) :
    u ∈ vertices (contact_set A w) (pull A q) := by
  obtain ⟨z,hz⟩ := (pregrid_iff A u).mp lu
  have nonneg (i : Fin 4) : 0 ≤ z i := by
    have hi : 0 ≤ (edge A *ᵥ u) i := by
      apply hu ((LinearMap.proj i).comp (edge A).mulVecLin) 0
      intro v hv
      obtain ⟨x,_,rfl⟩ := (vertices_iff A w q v).mp hv
      change 0 ≤ (edge A *ᵥ pull A x) i
      rw [apply_pull reg]
      exact Nat.cast_nonneg _
    rw [← hz] at hi
    exact_mod_cast (show 0 ≤ (z i:ℝ) from hi)
  let x := fun i => (z i).toNat
  have eq : edge A *ᵥ u = counts x := by
    rw [← hz]
    ext i
    change (z i:ℝ) = ((z i).toNat:ℝ)
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (nonneg i)]
  have h : Graviterra.Criterion.Hull (D w q) x := by
    intro f b sup
    rw [← eval_counts,← eq]
    apply hu ((evalF f).comp (edge A).mulVecLin) b
    intro v hv
    obtain ⟨y,hy,rfl⟩ := (vertices_iff A w q v).mp hv
    change b ≤ evalF f (edge A *ᵥ pull A y)
    rw [apply_pull reg,eval_counts]
    exact sup y hy
  apply (vertices_iff _ _ _ _).mpr
  refine ⟨x,r.2.2.2.1 x h,?_⟩
  apply Matrix.mulVec_injective_of_det_ne_zero (regular reg)
  exact (apply_pull reg x).trans eq.symm

theorem transport_parity (r : Config N w q) (reg : A.det ≠ 0) {u : Point}
    (lu : u ∈ pregrid A) :
    ∃ v ∈ vertices (contact_set A w) (pull A q), ∃ y ∈ pregrid A, y+y = u+v := by
  obtain ⟨z,hz⟩ := (pregrid_iff A u).mp lu
  let s := Finset.univ.filter fun i => z i % 2 = 1
  obtain ⟨x,hx,par⟩ := r.2.2.1 s
  let b : IntRow 4 := fun i => (z i + x i) / 2
  have eq : asReal b + asReal b = asReal z + counts x := by
    ext i
    have e : x i % 2 = 1 ↔ z i % 2 = 1 := by
      simpa [oddSet,s] using (show i ∈ oddSet x ↔ i ∈ s by rw [par])
    have hi : b i + b i = z i + x i := by unfold b;omega
    simp only [Pi.add_apply,asReal,counts]
    exact_mod_cast hi
  let y := (edge A)⁻¹ *ᵥ asReal b
  have ey : edge A *ᵥ y = asReal b := by
    rw [show y = (edge A)⁻¹ *ᵥ asReal b from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (regular reg)),Matrix.one_mulVec]
  exact ⟨pull A x,(vertices_iff _ _ _ _).mpr ⟨x,hx,rfl⟩,y,
    (pregrid_iff A _).mpr ⟨b,ey.symm⟩,by
      apply Matrix.mulVec_injective_of_det_ne_zero (regular reg)
      rw [Matrix.mulVec_add,Matrix.mulVec_add,ey,apply_pull reg,eq,hz]⟩

theorem transport_exposed (r : Config N w q) (reg : A.det ≠ 0) :
    ∃ g : Point → Point →ₗ[ℝ] ℝ, ∀ v ∈ contact_set A w,
      g v v = 0 ∧ 0 < g v (pull A q) ∧ ∀ u ∈ contact_set A w, u ≠ v → 0 < g v u := by
  obtain ⟨g,z,cross,top⟩ := r.2.2.2.2
  let h (i : Fin 14) := (evalF (g i)).comp (edge A).mulVecLin
  have he (i) (x : Fin 4 → ℕ) : h i (pull A x) = total (g i) x := by
    change evalF (g i) (edge A *ᵥ pull A x) = _
    rw [apply_pull reg,eval_counts]
  let j := Function.invFun (fun i => pull A (w i))
  refine ⟨fun v => h (j v),?_⟩
  intro v hv
  have eq : pull A (w (j v)) = v := Function.invFun_eq ((member A w v).mp hv)
  refine ⟨?_,by rw [he];exact top _,?_⟩
  · exact (congrArg (h (j v)) eq.symm).trans ((he _ _).trans (z _))
  intro u hu ne
  obtain ⟨k,rfl⟩ := (member A w u).mp hu
  rw [he]
  apply cross
  intro e
  exact ne (by rw [← e]; exact eq)

end Graviterra.Adapter

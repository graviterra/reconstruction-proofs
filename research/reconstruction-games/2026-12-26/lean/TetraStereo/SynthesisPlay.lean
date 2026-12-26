module
public import TetraStereo.BinaryClosure

@[expose] public section
/-! Graviterra · The unique optimal laws are the centered equalizers. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I : Type} [Fintype I] {G : Game I I}
  {u v : Mix I} {θ ε α : ℝ} {l b : ℚ}


theorem Realizes.controls (h : Realizes G u v θ ε) (he : 0 < ε) (hu : ε < 1) :
    (∀ c, G.Control (fun _ => u) c θ ε) ∧ (∀ r, G.Control r (fun _ => v) θ ε) := by
  obtain ⟨⟨x,p,_,_,_,hx⟩,y,q,_,_,_,hy⟩ := h.strong
  have ex : Spectral.MaxSecure G θ (fun _ => x) :=
    fun c _ hh => (tendsto_nhds_unique ((hx c).1.limit []) hh).le
  have ey : Spectral.MinSecure G θ (fun _ => y) :=
    fun r _ hh => (tendsto_nhds_unique hh ((hy r).1.limit [])).le
  have hl : Spectral.Live G [] := by simp [Spectral.Live]
  have hu' : x.p = u.p := h.unique.2.1 _ ex [] hl
  have hv' : y.p = v.p := h.unique.2.2 _ ey [] hl
  constructor
  · intro c
    refine ⟨he.le,hu,fun w => ?_,fun w => h.row_fast (c w)⟩
    simpa only [joint,hu'] using (hx c).1.center w
  · intro r
    refine ⟨he.le,hu,fun w => ?_,fun w => h.col_fast (r w)⟩
    simpa only [joint,hv'] using (hy r).1.center w

theorem Realizes.equations (h : Realizes G u v θ ε) (he : 0 < ε) (hu : ε < 1) :
    G.rowEqual u.p θ ∧ G.colEqual v.p θ := by
  obtain ⟨a,d⟩ := h.controls he hu
  refine ⟨⟨h.row_pos,fun j => ?_,fun j => ?_⟩,h.col_pos,fun i => ?_,fun i => ?_⟩
  · by_contra! e
    have hh := h.row_fast (point j)
    simp [joint,point] at hh
    simp [waiting,e,u.prob] at hh
    exact hu.not_ge hh
  · simpa [joint,point] using (a (fun _ => point j)).center []
  · by_contra! e
    have hh := h.col_fast (point i)
    simp [joint,point] at hh
    simp [waiting,e,v.prob] at hh
    exact hu.not_ge hh
  · simpa [joint,point] using (d (fun _ => point i)).center []

theorem Realizes.right (h : Realizes G u v θ ε) (he : 0 < ε) (hu : ε < 1)
    (w : I → ℝ) (hw : ∀ i, ∑ j, G.gap θ i j * w j = 0) : ∃ s : ℝ, w = s • v.p := by
  have nz : v.p ≠ 0 := by intro e;have h1 := v.prob;simp [e] at h1
  let A := center G θ
  have hk : Submodule.span ℝ {v.p} = LinearMap.ker A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
      ext i
      change ∑ j, G.gap θ i j * v.p j = 0
      simpa only [mul_comm (v.p _)] using (h.equations he hu).2.2.2 i
    rw [finrank_span_singleton nz]
    have hr : A.rank + finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card I := by
      rw [←finrank_range_mulVecLin,LinearMap.finrank_range_add_finrank_ker,finrank_pi]
    have hr' : A.rank + 1 = Fintype.card I := h.rank
    omega
  have hm : w ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr (funext hw)
  rw [←hk,Submodule.mem_span_singleton] at hm
  exact hm.imp fun _ e => e.symm

end Graviterra.Absorption.Binary

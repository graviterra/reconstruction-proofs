module
public import TetraStereo.Geometry

/-! Graviterra · Transporting simple top geometry under permutation of the axes. -/
@[expose] public section
noncomputable section
namespace Graviterra.Height
open Finset
open scoped Classical

variable {L : AddSubgroup Point} {P H C : Finset Point} {q : Point}
  {g : Point → Point →ₗ[ℝ] ℝ}

private def pull (τ : Equiv.Perm (Fin 4)) : Point →ₗ[ℝ] Point where
  toFun x i := x (τ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem pull_inv (τ : Equiv.Perm (Fin 4)) (x : Point) :
    pull τ.symm (pull τ x) = x := by
  ext i
  change x (τ (τ.symm i)) = _
  rw [Equiv.apply_symm_apply]

private theorem pull_unit (τ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    pull τ.symm (unit i) = unit (τ i) := by
  ext j
  change unit i (τ.symm j) = _
  simp only [unit,Equiv.symm_apply_eq]

theorem reindex (r : Geometry L P H C q g) (τ : Equiv.Perm (Fin 4)) :
    ∃ L' P' H' C' g', Geometry L' P' H' C' (fun i => q (τ i)) g' ∧
      ∀ x : Point, x ∈ L' ↔ (fun i => x (τ.symm i)) ∈ L := by
  let F := pull τ
  let G := pull τ.symm
  let L' := L.comap G.toAddMonoidHom
  let g' := fun v => (g (G v)).comp G
  have GF : ∀ x, G (F x) = x := pull_inv τ
  have FG : ∀ x, F (G x) = x := pull_inv τ.symm
  have Gin : Function.Injective G := Function.LeftInverse.injective FG
  have mem (x : Point) : x ∈ L' ↔ G x ∈ L := Iff.rfl
  have img (A : Finset Point) (x : Point) : x ∈ A.image F ↔ G x ∈ A := by
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rwa [GF]
    exact fun h => mem_image.mpr ⟨G x,h,FG x⟩
  have box (x : Point) : Box (G x) ↔ Box x := by
    constructor
    · intro h i
      have b := h (τ i)
      change 0 ≤ x (τ.symm (τ i)) ∧ x (τ.symm (τ i)) < 1 at b
      simpa using b
    exact fun h i => h (τ.symm i)
  have height (x : Point) : ht (G x) = ht x := Equiv.sum_comp τ.symm x
  have verts (x : Point) : x ∈ vertices (C.image F) (F q) ↔ G x ∈ vertices C q := by
    have e : vertices (C.image F) (F q) = (vertices C q).image F := by
      simp only [vertices,image_insert,map_zero]
    rw [e,img]
  refine ⟨L',P.image F,H.image F,C.image F,g',?_,mem⟩
  change Geometry L' (P.image F) (H.image F) (C.image F) (F q) g'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun v => r.integers (fun i => v (τ.symm i))
  · intro x
    rw [img,r.all,box,mem]
  · intro x
    rw [img,r.classes,box,mem]
    simp only [Integral,height]
  · exact fun x hx => r.lattice _ ((verts _).mp hx)
  · intro x hx i
    have h := r.upper _ ((verts _).mp hx) (τ i)
    change x (τ.symm (τ i)) ≤ q (τ i) at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  · intro i
    rw [img,map_sub,GF]
    change q - pull τ.symm (unit i) ∈ C
    rw [pull_unit]
    exact r.axes _
  · intro x hx
    obtain ⟨p,hp,y,hy,e⟩ := r.parity (G x) hx
    refine ⟨F p,(verts _).mpr (by rwa [GF]),F y,(mem _).mpr (by rwa [GF]),?_⟩
    apply Gin
    rw [map_add,map_add,GF,GF,e]
  · intro x hx hull
    apply (verts x).mpr
    refine r.empty (G x) hx ?_
    intro f b h
    exact hull (f.comp G) b (fun v hv => h _ ((verts _).mp hv))
  · intro v hv
    obtain ⟨eq,top,other⟩ := r.exposed _ ((img _ _).mp hv)
    refine ⟨eq,?_,fun w hw ne => other _ ((img _ _).mp hw) (Gin.ne ne)⟩
    change 0 < g (G v) (G (F q))
    rwa [GF]

#print axioms reindex
end Graviterra.Height

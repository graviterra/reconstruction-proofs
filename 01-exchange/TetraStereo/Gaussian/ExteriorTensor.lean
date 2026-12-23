module
public import TetraStereo.Gaussian.Exchange
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Graviterra · Exterior tensor coordinates of the finite shear model -/
@[expose] public section
noncomputable section
namespace Graviterra.Reconstruction.ExchangeData
open Function Filter Shear Gaussian Module

abbrev Plane (N : ℕ) := Fin 3 → R N
abbrev Exterior (N : ℕ) := ExteriorAlgebra (R N) (Plane N)
abbrev Powers (N m : ℕ) := PiTensorProduct (R N) (fun _ : Fin m => Exterior N)

def unitVector (N : ℕ) := Pi.basisFun (R N) (Fin 3)

def monomial (N : ℕ) (i : Site) : Exterior N :=
  let e := ExteriorAlgebra.ι (R N) (M := Plane N) ∘ unitVector N
  (if (occupancy i).1 then e 0 else 1) * (if (occupancy i).2.1 then e 1 else 1) *
    (if (occupancy i).2.2 then e 2 else 1)

def change (N : ℕ) (c d : ℤ) : Plane N →ₗ[R N] Plane N :=
  (unitVector N).constr (R N) (fun j =>
    if j = 0 then unitVector N 0 + (2 * (d : R N)) • unitVector N 1 else
    if j = 1 then (1 + 2 * (c : R N)) • unitVector N 1 else unitVector N 2)

def repeated (m : ℕ) {N : ℕ} (f : Exterior N →ₗ[R N] Exterior N) :
    Powers N m →ₗ[R N] Powers N m :=
  PiTensorProduct.map (fun _ : Fin m => f)

def bits : Site ≃ Finset (Fin 3) where
  toFun i := Finset.univ.filter (fun j =>
    if j = 0 then (occupancy i).1 else if j = 1 then (occupancy i).2.1 else (occupancy i).2.2)
  invFun s := occupancy.symm (decide (0 ∈ s),decide (1 ∈ s),decide (2 ∈ s))
  left_inv := by
    intro i
    simp
  right_inv := by
    intro s
    ext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl|rfl|rfl <;> simp

def pairedBasis (N : ℕ) : Basis Site (R N) (Exterior N) :=
  (unitVector N).ExteriorAlgebra.reindex bits.symm

theorem pairedBasis_eq (N : ℕ) (i : Site) : pairedBasis N i = monomial N i := by
  rw [pairedBasis,Basis.reindex_apply,Equiv.symm_symm,ExteriorAlgebra.basis_apply]
  unfold ExteriorAlgebra.ιMulti_family
  erw [ExteriorAlgebra.ιMulti_apply]
  let w (i : Site) : List (Fin 3) :=
    (if (occupancy i).1 then [0] else []) ++
      (if (occupancy i).2.1 then [1] else []) ++ (if (occupancy i).2.2 then [2] else [])
  have e : List.ofFn (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.prodEquiv.symm (bits i)).2) = w i := by
    apply List.SortedLT.eq_of_mem_iff (List.sortedLT_ofFn_iff.mpr (OrderEmbedding.strictMono _))
    · rcases i with ⟨(_|_),(_|_),(_|_)⟩ <;> decide
    intro j
    rw [List.mem_ofFn]
    refine (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.prodEquiv.symm (bits i)).2 j).trans ?_
    change j ∈ bits i ↔ _
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases i with ⟨(_|_),(_|_),(_|_)⟩ <;> rcases hj with rfl|rfl|rfl <;> decide
  have m := congrArg (fun l => (List.map
    (ExteriorAlgebra.ι (R N) (M := Plane N) ∘ unitVector N) l).prod) e
  simp only [List.map_ofFn] at m
  refine m.trans ?_
  rcases i with ⟨(_|_),(_|_),(_|_)⟩ <;> simp [monomial,w,occupancy,mul_assoc]

theorem change_apply (N : ℕ) (c d : ℤ) (j : Fin 3) :
    change N c d (unitVector N j) =
    if j = 0 then unitVector N 0 + (2 * (d : R N)) • unitVector N 1 else
    if j = 1 then (1 + 2 * (c : R N)) • unitVector N 1 else unitVector N 2 := by
  unfold change
  exact Basis.constr_basis _ _ _ _

theorem wedges (N : ℕ) (c d : ℤ) (j : Site) :
    ExteriorAlgebra.map (change N c d) (pairedBasis N j) =
      if j.2.2 then (1 + 2 * (c : R N)) • pairedBasis N j else
      if j.2.1 then pairedBasis N j + (2 * (d : R N)) • pairedBasis N (j.1,true,true) else
      pairedBasis N j := by
  rcases j with ⟨(_|_),(_|_),(_|_)⟩ <;> simp [pairedBasis_eq,monomial,occupancy,
    change_apply,add_mul]

set_option maxHeartbeats 1000000 in
theorem matrix_wedges (N : ℕ) (c d : ℤ) :
    LinearMap.toMatrix (pairedBasis N) (pairedBasis N)
      (ExteriorAlgebra.map (change N c d)).toLinearMap = close (increment N c d) := by
  ext i j
  rw [LinearMap.toMatrix_apply,AlgHom.toLinearMap_apply,wedges]
  rcases i with ⟨(_|_),(_|_),(_|_)⟩ <;>
    rcases j with ⟨(_|_),(_|_),(_|_)⟩ <;>
    simp [close,increment,low]

def powerBasis (N m : ℕ) : Basis (Word m) (R N) (Powers N m) :=
  Basis.piTensorProduct (fun _ : Fin m => pairedBasis N)

theorem tensor_matrix (N m : ℕ) (f : Exterior N →ₗ[R N] Exterior N) :
    LinearMap.toMatrix (powerBasis N m) (powerBasis N m) (repeated m f) =
      tp m (LinearMap.toMatrix (pairedBasis N) (pairedBasis N) f) := by
  ext x y
  simp only [LinearMap.toMatrix_apply, powerBasis, Basis.piTensorProduct_apply,
    repeated, PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply,tp_apply]

theorem tensor_run (N m : ℕ) (f : Exterior N →ₗ[R N] Exterior N) (x : Powers N m) :
    (powerBasis N m).equivFun (repeated m f x) =
      Shear.run m (LinearMap.toMatrix (pairedBasis N) (pairedBasis N) f)
        ((powerBasis N m).equivFun x) := by
  have eq := LinearMap.toMatrix_mulVec_repr (powerBasis N m) (powerBasis N m) (repeated m f) x
  rw [tensor_matrix] at eq
  exact eq.symm

/-- A component really is a tensor power of the exterior algebra. Every
word coordinate, every frame matrix and both operators are transported. -/
theorem exterior_tensor (N m : ℕ) :
    ∃ (b : Basis Site (R N) (Exterior N))
      (p : Basis (Word m) (R N) (Powers N m)) (e : Stage N m ≃+ Powers N m),
      (∀ i, b i = monomial N i) ∧
      (∀ w, p w = PiTensorProduct.tprod (R N) (fun i => monomial N (w i))) ∧
      (∀ x, p.equivFun (e x) = coordinates N m x) ∧
      (∀ (B : Mat N) x, p.equivFun (repeated m (Matrix.toLin b b B) (e x)) =
        Shear.run m B (coordinates N m x)) ∧
      (∀ x, e (U N m x) = repeated m (ExteriorAlgebra.map (change N 0 1)).toLinearMap (e x)) ∧
      (∀ x, e (L N m x) = repeated m (ExteriorAlgebra.map (change N 1 0)).toLinearMap (e x)) := by
  let p := powerBasis N m
  let a := AddEquiv.ofBijective (Shear.read N m) (read_bijective N m)
  let e := a.trans p.equivFun.symm.toAddEquiv
  have read_eq (m : ℕ) : coordinates N m = Shear.read N m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg liftRead ih
  have rep (x : Stage N m) : p.equivFun (e x) = Shear.read N m x :=
    p.equivFun.apply_symm_apply (a x)
  refine ⟨pairedBasis N,p,e,pairedBasis_eq N,?_,?_,?_,?_,?_⟩
  · intro w
    simp only [p,powerBasis,Basis.piTensorProduct_apply,pairedBasis_eq]
  · intro x
    rw [read_eq]
    exact rep x
  · intro B x
    rw [read_eq,tensor_run,LinearMap.toMatrix_toLin]
    exact congrArg (Shear.run m B) (rep x)
  · intro x
    apply p.equivFun.injective
    rw [rep,read_U,tensor_run,matrix_wedges]
    exact congrArg (Shear.run m _) (rep x).symm
  · intro x
    apply p.equivFun.injective
    rw [rep,read_L,tensor_run,matrix_wedges]
    exact congrArg (Shear.run m _) (rep x).symm

#print axioms exterior_tensor
end Graviterra.Reconstruction.ExchangeData
end

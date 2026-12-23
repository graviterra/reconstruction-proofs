module
public import TetraStereo.EdgeCap
public import TetraStereo.Width
@[expose] public section
/-! Graviterra · Reducing arbitrary original columns to top-first coordinates. -/
noncomputable section
open Set Matrix
namespace Graviterra.EdgeIndex
open Graviterra.FirstWin Graviterra.Height
open scoped Classical

variable {A : Edge} {P H C : Finset Point} {q : Point}
  {g : Point → Point →ₗ[ℝ] ℝ}

private def shear (A : Edge) (i j : Fin 4) (k : ℤ) :=
  A.updateRow i (A i + k • A j)

private def modify (z : IntRow 4) (i j : Fin 4) (k : ℤ) : IntRow 4 :=
  fun l => if l=i then z i + k * z j else z l

private theorem shear_eval (A : Edge) (i j : Fin 4) (k : ℤ) (x : Point) (l : Fin 4) :
    (edge (shear A i j k) *ᵥ x) l =
    if l=i then (edge A *ᵥ x) i + (k:ℝ) * (edge A *ᵥ x) j else (edge A *ᵥ x) l := by
  by_cases e : l=i
  · subst l
    simp [edge,shear,Matrix.mulVec,dotProduct,Matrix.updateRow_self,
      add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  simp [e,edge,shear,Matrix.mulVec,dotProduct]

private theorem shear_action (A : Edge) (i j : Fin 4) (k : ℤ)
    {x : Point} {z : IntRow 4} (e : edge A *ᵥ x = asReal z) :
    edge (shear A i j k) *ᵥ x = asReal (modify z i j k) := by
  ext l
  rw [shear_eval,e]
  by_cases eq : l=i <;> simp [modify,eq,asReal]

private theorem shear_eq (A : Edge) {i j : Fin 4} (ne : i ≠ j) (k : ℤ) :
    pregrid (shear A i j k) = pregrid A := by
  ext x
  rw [pregrid_iff,pregrid_iff]
  constructor
  · rintro ⟨z,e⟩
    refine ⟨modify z i j (-k),?_⟩
    ext l
    by_cases eq : l=i
    · subst l
      have a := congrFun e i
      have b := congrFun e j
      rw [shear_eval,ite_eq_left rfl] at a
      rw [shear_eval,ite_eq_right ne.symm] at b
      simp only [asReal] at a b
      simp [modify,asReal,a,b]
    have el := congrFun e l
    rw [shear_eval,ite_eq_right eq] at el
    simpa [modify,asReal,eq] using el
  rintro ⟨z,e⟩
  exact ⟨_,(shear_action A i j k e.symm).symm⟩

private theorem shear_det (A : Edge) {i j : Fin 4} (ne : i ≠ j) (k : ℤ) :
    (shear A i j k).det = A.det := Matrix.det_updateRow_add_smul_self A ne k

private theorem reduce (reg : A.det ≠ 0) (hq : q ∈ pregrid A) (ne : q ≠ 0) :
    ∃ (B : Edge) (d : ℤ), B.det = A.det ∧ pregrid B = pregrid A ∧ d ≠ 0 ∧
      edge B *ᵥ q = (d:ℝ) • pole 3 := by
  let r := fun m : ℕ => ∃ (B : Edge) (z : IntRow 4),
    B.det = A.det ∧ pregrid B = pregrid A ∧ edge B *ᵥ q = asReal z ∧
      (∑ i, (z i).natAbs) = m
  obtain ⟨y,hy⟩ := (pregrid_iff A q).mp hq
  have ex : ∃ m, r m := ⟨_,A,y,rfl,rfl,hy.symm,rfl⟩
  obtain ⟨B,z,det,grid,eq,mn⟩ := Nat.find_spec ex
  have no (i j : Fin 4) (diff : i ≠ j) (nz : z j ≠ 0)
      (le : (z j).natAbs ≤ (z i).natAbs) : False := by
    let k := -(z i / z j)
    let v := modify z i j k
    have minimal : Nat.find ex ≤ ∑ l, (v l).natAbs := Nat.find_min' ex
      ⟨shear B i j k,v,(shear_det B diff k).trans det,(shear_eq B diff k).trans grid,
        shear_action B i j k eq,rfl⟩
    have lt : (v i).natAbs < (z i).natAbs := by
      have vv : v i = z i % z j := by
        simp [v,modify,k,Int.emod_def];ring
      rw [vv]
      have low := Int.emod_nonneg (z i) nz
      have hi := Int.emod_lt_abs (z i) nz
      rw [← Int.natCast_natAbs] at hi
      omega
    rw [← mn] at minimal
    apply minimal.not_gt
    apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ _,lt⟩
    intro a _
    by_cases e : a = i
    · exact e ▸ lt.le
    simp [v,modify,e]
  have some : ∃ j, z j ≠ 0 := by
    by_contra! zero
    apply ne
    apply Matrix.mulVec_injective_of_det_ne_zero (regular (det ▸ reg : B.det ≠ 0))
    rw [eq,Matrix.mulVec_zero]
    ext i
    simp [asReal,zero]
  obtain ⟨j,nz⟩ := some
  have rest (i) (diff : i ≠ j) : z i = 0 := by
    by_contra h
    rcases le_total (z j).natAbs (z i).natAbs with le|le
    · exact no i j diff nz le
    exact no j i diff.symm h le
  by_cases e : j = 0
  · subst j
    refine ⟨B,z 0,det,grid,nz,?_⟩
    rw [eq]
    ext l
    by_cases u : l = 0
    · subst l;simp [asReal,pole]
    simp [asReal,pole,u,rest _ u]
  have ej : (0:Fin 4) ≠ j := Ne.symm e
  let B' := shear B 0 j 1
  have ee := shear_action B 0 j 1 eq
  refine ⟨shear B' j 0 (-1),z j,(shear_det B' e _).trans
    ((shear_det B ej _).trans det),(shear_eq B' e _).trans
      ((shear_eq B ej _).trans grid),nz,?_⟩
  rw [shear_action B' j 0 _ ee]
  ext l
  by_cases lj : l = j
  · subst l; simp [modify,asReal,pole,e,rest 0 ej]
  by_cases l0 : l = 0
  · subst l; simp [modify,asReal,pole,ej,rest 0 ej]
  simp [modify,asReal,pole,lj,l0,rest l lj]

/-- Parity and emptiness force a primitive top. Integral row operations
place it first without altering the pregrid or the determinant. -/
theorem top_first (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0) :
    ∃ B : Edge, B.det = A.det ∧ pregrid B = pregrid A ∧ edge B *ᵥ q = pole 3 := by
  have qne : q ≠ 0 := by
    intro eq
    have := top_large r 0
    norm_num [eq] at this
  obtain ⟨B,d,det,gr,nz,eq⟩ := reduce reg (r.lattice _ (top_vertex _ _)) qne
  have rb : Geometry (pregrid B) P H C q g := gr.symm ▸ r
  obtain ⟨c,f,cfg⟩ := norm_config rb (det ▸ reg)
  have nd : (d:ℝ) ≠ 0 := by exact_mod_cast nz
  have ax : (d:ℝ)⁻¹ • (edge B *ᵥ q) ∈ grid 4 := by
    rw [eq,inv_smul_smul₀ nd]
    refine (grid_iff _).mpr ⟨Pi.single 0 1,?_⟩
    ext i
    by_cases e : i=0
    · subst i; simp [asReal,pole]
    simp [asReal,pole,e]
  obtain ⟨k,hk⟩ := primitive_top cfg _ ax
  have prod : d*k = 1 := by
    have dd : (d:ℝ) * (k:ℝ) = 1 := by rw [← hk,mul_inv_cancel₀ nd]
    exact_mod_cast dd
  have one : d.natAbs = 1 := by
    have e := congrArg Int.natAbs prod
    rw [Int.natAbs_mul,Int.natAbs_one] at e
    exact Nat.eq_one_of_mul_eq_one_right e
  rcases Int.isUnit_iff.mp (Int.isUnit_iff_natAbs_eq.mpr one) with s|s
  · exact ⟨B,det,gr,by simpa [s] using eq⟩
  have neg : edge (-B) = -edge B := by ext i j;simp [edge]
  have ge : pregrid (-B) = pregrid B := by
    ext x
    change edge (-B) *ᵥ x ∈ grid 4 ↔ edge B *ᵥ x ∈ grid 4
    rw [neg,Matrix.neg_mulVec,neg_mem_iff]
  refine ⟨-B,by simp [det_neg,det],ge.trans gr,?_⟩
  rw [neg,Matrix.neg_mulVec,eq,s]
  simp

/-- Determinant obstruction in arbitrary original lattice coordinates. -/
theorem index_obstruction (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0) :
    (P.card : ℝ) * (∏ i, q i) < 2 * (ht q - 1)^3 := by
  obtain ⟨B,det,gr,eq⟩ := top_first r reg
  exact simple_determinant (A := B) (gr.symm ▸ r) (det ▸ reg) eq

/-- The index bound depends only on the integral edge matrix, the
geometric hypotheses, affordability and budget. -/
theorem index_bound (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0)
    {w : Point} {N : ℕ} (cost : Affordable C w N) (budget : N ≤ 29) :
    P.card = A.det.natAbs ∧ A.det.natAbs ≤ 1806 ∧ (H.card:ℝ) < m q ∧ m q ≤ N := by
  have cap := Graviterra.Height.simple_index r cost budget (index_obstruction r reg)
  have e := residue_card reg r.all
  exact ⟨e,e ▸ cap⟩

end Graviterra.EdgeIndex

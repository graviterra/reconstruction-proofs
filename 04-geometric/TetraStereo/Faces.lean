module
public import TetraStereo.Measure
@[expose] public section
/-! Graviterra · The projected volume from disjoint lower faces. -/
noncomputable section
open Set
namespace Graviterra.FirstWin
open Matrix MeasureTheory
variable {n : ℕ}

abbrev Row (n : ℕ) := Fin n → ℝ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def pole (n : ℕ) : Row (n+1) := Pi.single 0 1

def drop (n : ℕ) : Row (n+1) →ₗ[ℝ] Row n where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def zone (M : Sq (n+1)) : Set (Row n) :=
  ((drop n).comp (Matrix.mulVecLin M)) '' Icc 0 1


theorem pole_projection (n : ℕ) : Projection (pole n) (drop n) := by
  constructor
  · funext i
    change pole n i.succ = 0
    exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
  intro x y eq
  refine ⟨y 0 - x 0,?_⟩
  funext j
  cases j using Fin.cases with
  | zero => simp [pole]
  | succ i =>
    have e : x i.succ = y i.succ := congrFun eq i
    simp [pole,e]

private def minorAt (M : Sq (n+1)) (i : Fin (n+1)) : Sq n :=
  M.submatrix Fin.succ i.succAbove

private theorem minor_det (M : Sq (n+1)) (sum : M *ᵥ 1 = pole n)
    (i : Fin (n+1)) : |(minorAt M i).det| = |M.det| := by
  have e : (M.updateCol i (pole n)).det = M.det := by
    have col : pole n = (fun k => ∑ j, (1 : ℝ) • M k j) := by
      rw [← sum]
      ext k
      simp [Matrix.mulVec,dotProduct]
    rw [col,det_updateCol_sum M i (fun _ => 1),one_smul]
  have det := det_succ_column (M.updateCol i (pole n)) i
  rw [Finset.sum_eq_single 0] at det
  · rw [e,Matrix.updateCol_self] at det
    have same : (M.updateCol i (pole n)).submatrix (0 : Fin (n+1)).succAbove i.succAbove =
        minorAt M i := by
      ext r j
      rw [submatrix_apply,Matrix.updateCol_ne (i.succAbove_ne j),
        Fin.zero_succAbove]; rfl
    rw [same] at det
    rw [det,abs_mul,abs_mul,abs_pow]
    simp [pole]
  · intro j _ ne
    rw [Matrix.updateCol_self,show pole n j = 0 from Pi.single_eq_of_ne ne _,mul_zero,zero_mul]
  · simp

private def cube (n : ℕ) : Set (Row n) := Set.univ.pi (fun _ => Ioo 0 1)

private def piece (M : Sq (n+1)) (i : Fin (n+1)) : Set (Row n) :=
  Matrix.mulVecLin (minorAt M i) '' cube n

private theorem bounds {u : Row n} (hu : u ∈ cube n) (i : Fin (n+1)) :
    ∃ x : Row (n+1), x ∈ Icc 0 1 ∧ x i = 0 ∧ (∀ j, j ≠ i → 0 < x j) ∧
      ∀ j, x (i.succAbove j) = u j := by
  let x : Row (n+1) := i.insertNth 0 u
  have at_i : x i = 0 := Fin.insertNth_apply_same _ _ _
  have rest (j : Fin n) : x (i.succAbove j) = u j := Fin.insertNth_apply_succAbove _ _ _ _
  have b (j) (ne : j ≠ i) : 0 < x j ∧ x j < 1 := by
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
    rw [rest];exact hu k (mem_univ k)
  refine ⟨x,⟨?_,?_⟩,at_i,fun j ne => (b j ne).1,rest⟩
  · intro j
    by_cases eq : j = i
    · exact (eq ▸ at_i).symm.le
    exact (b j eq).1.le
  intro j
  by_cases eq : j = i
  · subst j; rw [at_i]; exact zero_le_one
  exact (b j eq).2.le

private theorem lift_piece (M : Sq (n+1)) (i : Fin (n+1))
    {z : Row n} (hz : z ∈ piece M i) :
    ∃ x : Row (n+1), x ∈ Icc 0 1 ∧ x i = 0 ∧ (∀ j, j ≠ i → 0 < x j) ∧
      drop n (M *ᵥ x) = z := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨x,hx,xi,pos,e⟩ := bounds hu i
  refine ⟨x,hx,xi,pos,?_⟩
  funext k
  change (M *ᵥ x) k.succ = (minorAt M i *ᵥ u) k
  simp only [Matrix.mulVec,dotProduct]
  rw [Fin.sum_univ_succAbove (fun j => M k.succ j * x j) i,xi,mul_zero,zero_add]
  simp only [e,minorAt,Matrix.submatrix_apply]

private theorem separate (M : Sq (n+1)) (sum : M *ᵥ 1 = pole n)
    (reg : M.det ≠ 0) : Pairwise (Function.onFun Disjoint (piece M)) := by
  intro i j ne
  refine Set.disjoint_left.mpr ?_
  intro z hi hj
  obtain ⟨x,_,xi,px,ex⟩ := lift_piece M i hi
  obtain ⟨y,_,yj,py,ey⟩ := lift_piece M j hj
  obtain ⟨r,e⟩ := (pole_projection n).fiber _ _ (ex.trans ey.symm)
  rw [← sum,← Matrix.mulVec_smul,← Matrix.mulVec_add] at e
  have eq := Matrix.mulVec_injective_of_det_ne_zero reg e
  have ei := congrFun eq i
  have ej := congrFun eq j
  simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at ei ej
  linarith [px j ne.symm,py i ne]

/-- The relative interiors of all lower faces are disjoint after projection.
Each has the same measure, the absolute value of the full determinant. -/
theorem volume_zone (M : Sq (n+1)) (sum : M *ᵥ 1 = pole n)
    (reg : M.det ≠ 0) : ENNReal.ofReal (((n : ℝ)+1) * |M.det|) ≤ volume (zone M) := by
  have sub : (⋃ i, piece M i) ⊆ zone M := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨x,hx,_,_,ex⟩ := lift_piece M i hi
    exact ⟨x,hx,ex⟩
  have cv : Convex ℝ (cube n) := convex_pi (fun _ _ => convex_Ioo _ _)
  have meas (i : Fin (n+1)) : NullMeasurableSet (piece M i) volume :=
    (cv.linear_image (Matrix.mulVecLin (minorAt M i))).nullMeasurableSet volume
  have vol : volume (cube n) = 1 := by
    rw [cube,volume_pi,Measure.pi_pi];simp
  have v (i : Fin (n+1)) : volume (piece M i) = ENNReal.ofReal |M.det| := by
    rw [piece,Measure.addHaar_image_linearMap,Matrix.det_mulVecLin,vol,mul_one,minor_det M sum]
  apply le_trans _ (measure_mono sub)
  rw [measure_iUnion₀ (fun i j ne => (separate M sum reg ne).aedisjoint) meas,tsum_fintype]
  simp only [v,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity)]
  simp [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one]

end Graviterra.FirstWin

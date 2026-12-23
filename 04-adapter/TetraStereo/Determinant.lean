module
public import TetraStereo.Faces
@[expose] public section
/-! Graviterra · Strict determinant obstruction in any dimension ≥ 3. -/
noncomputable section
open Set Matrix MeasureTheory
namespace Graviterra.FirstWin
variable {n : ℕ}
  {L : AddSubgroup (Row (n+1))} [DiscreteTopology L] {V : Set (Row (n+1))}
  {c : Row (n+1) →ₗ[ℝ] ℝ} {h : Row (n+1) → Row (n+1) →ₗ[ℝ] ℝ}
  {A : Sq (n+1)} {t : Row (n+1)}


private theorem scaled_sum (A : Sq (n+1)) (t u : Row (n+1)) :
    (A * diagonal t) *ᵥ u = ∑ i, (u i * t i) • (A.col i) := by
  ext j
  simp only [Matrix.mulVec,dotProduct,Matrix.mul_diagonal,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.col_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DiscreteTopology L] in
private theorem scaled_support (a : Configuration L V (pole n) c h)
    (rays : ∀ i, A.col i ∈ V) (pos : ∀ i, 0 < t i)
    {u : Row (n+1)} (hu : 0 ≤ u) (v : Row (n+1)) (hv : v ∈ V) :
    0 ≤ h v ((A * diagonal t) *ᵥ u) ∧
    (∀ i, 0 < u i → A.col i ≠ v → 0 < h v ((A * diagonal t) *ᵥ u)) := by
  rw [scaled_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ u i * t i * h v (A.col i) :=
    mul_nonneg (mul_nonneg (hu i) (pos i).le) (a.nn (Or.inr (Or.inr (rays i))) hv)
  refine ⟨Finset.sum_nonneg nn,?_⟩
  intro i ui ne
  exact Finset.sum_pos' nn ⟨i,Finset.mem_univ _,mul_pos (mul_pos ui (pos i))
    ((a.support v hv).2.2 _ (rays i) ne)⟩

private theorem third (dim : 2 ≤ n) (regular : A.det ≠ 0) (x y : Row (n+1)) :
    ∃ i, A.col i ≠ x ∧ A.col i ≠ y := by
  classical
  have inj : Function.Injective A.col := by
    intro i j e
    by_contra ne
    have ee : Pi.single i (1:ℝ) = Pi.single j (1:ℝ) :=
      Matrix.mulVec_injective_of_det_ne_zero regular
        (by rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one,e])
    have := congrFun ee i
    rw [Pi.single_eq_same,Pi.single_eq_of_ne ne] at this
    exact one_ne_zero this
  by_contra! bad
  have sub : range A.col ⊆ ({x,y} : Set (Row (n+1))) := by
    rintro _ ⟨i,rfl⟩
    by_cases e : A.col i = x
    · exact Or.inl e
    exact Or.inr (bad i e)
  have bound := Set.ncard_le_ncard sub (by simp)
  rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin] at bound
  have small := Set.ncard_insert_le x ({y} : Set (Row (n+1)))
  rw [Set.ncard_singleton] at small
  omega

private theorem scaled_top (rep : A *ᵥ t = pole n) : (A * diagonal t) *ᵥ 1 = pole n := by
  rw [← Matrix.mulVec_mulVec]
  have e : diagonal t *ᵥ 1 = t := by ext i; simp [mulVec_diagonal]
  rw [e,rep]

/-- No nonzero quotient lattice point lies in the projected box. -/
theorem zone_avoids (a : Configuration L V (pole n) c h)
    (lattice : drop n '' (L : Set (Row (n+1))) = (grid n : Set (Row n)))
    (dim : 2 ≤ n) (rays : ∀ i, A.col i ∈ V) (regular : A.det ≠ 0)
    (pos : ∀ i, 0 < t i) (rep : A *ᵥ t = pole n) :
    ∀ z ∈ zone (A * diagonal t), z ∈ grid n → z = 0 := by
  rintro z ⟨u,⟨lo,hi⟩,rfl⟩ iz
  let x := (A * diagonal t) *ᵥ u
  change drop n x ∈ grid n at iz
  change drop n x = 0
  by_contra ne
  have diff : (A * diagonal t) *ᵥ (1-u) = pole n - x := by
    rw [Matrix.mulVec_sub,scaled_top rep]
  have left := scaled_support a rays pos lo
  have right := scaled_support a rays pos (sub_nonneg.mpr hi)
  have sx : x ∈ slab V h := by
    intro v hv
    have b := (right v hv).1
    rw [diff,map_sub,(a.support v hv).2.1] at b
    exact ⟨(left v hv).1,by linarith⟩
  obtain ⟨hx,hy,_⟩ := lift_contacts a (pole_projection n) sx (by rw [lattice];exact iz) ne
  obtain ⟨i,ix,iy⟩ := third dim regular x (pole n-x)
  by_cases e : 0 < u i
  · exact (lt_irrefl _ ((left _ hx).2 i e ix |>.trans_eq (a.support x hx).1))
  have b : 0 < (1-u) i := by change 0 < 1 - u i;linarith
  have f := (right _ hy).2 i b iy
  rw [diff,(a.support _ hy).1] at f
  exact (lt_irrefl _ f)

/-- Work in lattice coordinates with the primitive top as the first basis vector.
The columns of A are contacts. The positive vector t gives the top as A t. -/
theorem determinant_bound (a : Configuration L V (pole n) c h)
    (lattice : drop n '' (L : Set (Row (n+1))) = (grid n : Set (Row n)))
    (dim : 2 ≤ n) (rays : ∀ i, A.col i ∈ V) (regular : A.det ≠ 0)
    (pos : ∀ i, 0 < t i) (rep : A *ᵥ t = pole n) :
    ((n:ℝ)+1) * |A.det| * ∏ i, t i < 2 ^ n := by
  let M := A * diagonal t
  have sum : M *ᵥ 1 = pole n := scaled_top rep
  have cv : Convex ℝ (zone M) := (convex_Icc _ _).linear_image _
  have cp : IsCompact (zone M) := isCompact_Icc.image
    (((drop n).comp (Matrix.mulVecLin M)).continuous_of_finiteDimensional)
  have sym : ∀ z ∈ zone M, -z ∈ zone M := by
    rintro _ ⟨u,⟨lo,hi⟩,rfl⟩
    refine ⟨1-u,⟨sub_nonneg.mpr hi,sub_le_self _ lo⟩,?_⟩
    change drop n (M *ᵥ (1-u)) = -(drop n (M *ᵥ u))
    rw [Matrix.mulVec_sub,sum,map_sub,(pole_projection n).axis,zero_sub]
  have det : M.det = A.det * ∏ i, t i := by rw [show M = _ from rfl,det_mul,det_diagonal]
  have prod : 0 < ∏ i, t i := Finset.prod_pos (fun i _ => pos i)
  have reg : M.det ≠ 0 := by rw [det];exact mul_ne_zero regular prod.ne'
  let : NeZero n := ⟨by omega⟩
  have lt := lt_of_le_of_lt (volume_zone M sum reg)
    (compact_packing (zone M) cv cp sym (zone_avoids a lattice dim rays regular pos rep))
  rw [det,abs_mul,abs_of_pos prod,← mul_assoc] at lt
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0:ℝ) < 2 ^ n)).mp
    (by simpa [ENNReal.ofReal_pow] using lt)

end Graviterra.FirstWin

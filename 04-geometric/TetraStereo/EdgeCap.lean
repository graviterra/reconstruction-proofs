module
public import TetraStereo.ResidueIndex
@[expose] public section

/-! Graviterra · A cap for simple tops from the lattice and geometric hypotheses alone.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
open Set Matrix
namespace Graviterra.EdgeIndex
open Graviterra.FirstWin Graviterra.Height
open scoped Classical

variable {A : Edge} {P H C : Finset Point} {q : Point}
  {g : Point → Point →ₗ[ℝ] ℝ}

private def sumCost : Point →ₗ[ℝ] ℝ where
  toFun := ht
  map_add' := ht_add
  map_smul' u v := by simp [ht,Finset.mul_sum]

private theorem levels (r : Geometry (pregrid A) P H C q g) {x : Point} (hx : x ∈ C) :
    0 < ht x ∧ ht x < ht q := by
  constructor
  · apply Finset.sum_pos
    · intro i _
      by_cases eq : x = q - unit i
      · rw [eq]
        simp only [Pi.sub_apply,unit,ite_true]
        exact sub_pos.mpr (top_large r i)
      have e := pair_dom r hx (r.axes i) eq i
      simp only [Pi.sub_apply,unit,ite_true] at e
      linarith
    exact Finset.univ_nonempty
  have ne : x ≠ q := by
    intro e
    have hh := (r.exposed x hx).1
    have hp := (r.exposed x hx).2.1
    subst x
    exact hp.ne' hh
  have le := r.upper x (Graviterra.Height.contact hx)
  have small : ∃ i, x i < q i := by
    by_contra! bad
    exact ne (funext fun i => (le i).antisymm (bad i))
  obtain ⟨i,hi⟩ := small
  exact Finset.sum_lt_sum (fun j _ => le j) ⟨i,Finset.mem_univ i,hi⟩

private theorem image_digits (B : Point ≃ₗ[ℝ] Point) (C : Finset Point) (q : Point) (x : Point) :
    x ∈ digits (B '' (C : Set Point)) (B q) ↔ B.symm x ∈ vertices C q := by
  simp [digits,vertices,LinearEquiv.symm_apply_eq]
  have e : (∃ y ∈ C, B y = x) ↔ B.symm x ∈ C := by
    constructor
    · rintro ⟨y,hy,rfl⟩;simpa
    exact fun hx => ⟨_,hx,B.apply_symm_apply x⟩
  rw [e]

theorem norm_config (r : Geometry (pregrid A) P H C q g) (h : A.det ≠ 0) :
    ∃ (c : Point →ₗ[ℝ] ℝ) (f : Point → Point →ₗ[ℝ] ℝ),
      Configuration (grid 4) ((edge A).mulVecLin '' (C : Set Point)) (edge A *ᵥ q) c f := by
  have inj : Function.Injective (edge A).mulVecLin :=
    Matrix.mulVec_injective_of_det_ne_zero (regular h)
  let B := LinearEquiv.ofBijective (edge A).mulVecLin
    ⟨inj,LinearMap.surjective_of_injective inj⟩
  let c := sumCost.comp B.symm.toLinearMap
  let f := fun v : Point =>
    (g (B.symm v) q)⁻¹ • (g (B.symm v)).comp B.symm.toLinearMap
  have cv (x) : c (B x) = ht x := by
    change ht (B.symm (B x)) = _
    rw [B.symm_apply_apply]
  have fv (v x) : f (B v) (B x) = (g v q)⁻¹ * g v x := by simp [f]
  have mem (x) : B.symm x ∈ pregrid A ↔ x ∈ grid 4 := by
    change B (B.symm x) ∈ grid 4 ↔ _
    rw [B.apply_symm_apply]
  have forward {x} (hx : x ∈ vertices C q) : B x ∈ digits (B '' (C : Set Point)) (B q) :=
    (image_digits B C q (B x)).mpr (by simpa using hx)
  have integral : digits (B '' (C : Set Point)) (B q) ⊆ (grid 4 : Set Point) :=
    fun x hx => (mem x).mp (r.lattice _ ((image_digits B C q x).mp hx))
  refine ⟨c,f,show Configuration (grid 4) (B '' (C : Set Point)) (B q) c f from
    ⟨C.finite_toSet.image B,integral,?_,?_,?_,?_,?_⟩⟩
  · rw [cv]
    exact Finset.sum_pos (fun i _ => zero_lt_one.trans (top_large r i)) Finset.univ_nonempty
  · rintro _ ⟨v,hv,rfl⟩
    rw [cv,cv]
    exact levels r hv
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨zero,top,other⟩ := r.exposed v hv
    rw [fv,fv,zero,mul_zero,inv_mul_cancel₀ top.ne']
    refine ⟨rfl,rfl,?_⟩
    rintro _ ⟨w,hw,rfl⟩ ne
    rw [fv]
    exact mul_pos (inv_pos.mpr top) (other w hw (fun eq => ne (congrArg B eq)))
  · intro x hx
    obtain ⟨p,hp,y,hy,e⟩ := r.parity _ ((mem x).mpr hx)
    have mid : midpoint ℝ x (B p) = B y := by
      have eq := congrArg B e
      simp only [map_add,B.apply_symm_apply] at eq
      rw [midpoint_eq_smul_add,← eq,← two_smul ℝ,smul_smul,invOf_mul_self,one_smul]
    refine ⟨B p,forward hp,?_⟩
    rw [mid]
    exact (mem (B y)).mp (by simpa using hy)
  intro x hx hconv
  apply (image_digits B C q x).mpr
  apply r.empty _ ((mem x).mpr hx)
  intro w b onDigits
  let T := {y : Point | b ≤ w (B.symm y)}
  have sub : digits (B '' (C : Set Point)) (B q) ⊆ T := fun y hy =>
    onDigits _ ((image_digits B C q y).mp hy)
  have convex : Convex ℝ T := by
    intro u hu v hv s t hs ht eq
    change b ≤ w (B.symm u) at hu
    change b ≤ w (B.symm v) at hv
    change b ≤ w (B.symm _)
    simp only [map_add,map_smul,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hu hs,mul_le_mul_of_nonneg_left hv ht,
      congrArg (fun t => t * b) eq]
  exact convexHull_min sub convex hconv


/-- The auxiliary determinant hypothesis of the height theorem follows from
the original edge matrix and the normalized top, with no index assumption. -/
theorem simple_determinant (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0)
    (top : edge A *ᵥ q = pole 3) :
    (P.card : ℝ) * (∏ i, q i) < 2 * (ht q - 1)^3 := by
  obtain ⟨c,f,cfg⟩ := norm_config r reg
  rw [top] at cfg
  have rays (i : Fin 4) : pole 3 - (edge A).col i ∈ (edge A).mulVecLin '' (C : Set Point) := by
    refine ⟨q - unit i,r.axes i,?_⟩
    have eq : unit i = Pi.single i (1:ℝ) := by
      ext j
      by_cases e : j = i
      · subst j; simp [unit]
      simp [unit, e]
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_sub,top,eq,Matrix.mulVec_single_one]
  have estimate := Graviterra.FirstWin.simple_bound cfg (grid_projection 3) top
    (regular reg) (top_large r) rays
  rw [residue_card reg r.all,Nat.cast_natAbs,Int.cast_abs,← det_edge]
  exact estimate

/-- Index bound for a simple four-probe configuration over the preimage of
the full integer lattice by its integral edge matrix, in top-first coordinates. -/
theorem simple_cap (r : Geometry (pregrid A) P H C q g) (reg : A.det ≠ 0)
    (top : edge A *ᵥ q = pole 3) {w : Point} {N : ℕ}
    (cost : Affordable C w N) (budget : N ≤ 29) :
    P.card = A.det.natAbs ∧ A.det.natAbs ≤ 1806 ∧ (H.card:ℝ) < m q ∧ m q ≤ N := by
  have cap := Graviterra.Height.simple_index r cost budget (simple_determinant r reg top)
  have e := residue_card reg r.all
  exact ⟨e, e ▸ cap⟩

end Graviterra.EdgeIndex

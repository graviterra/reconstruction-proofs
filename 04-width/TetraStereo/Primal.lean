module
public import TetraStereo.Proof
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
/-!
# Graviterra · From support inequalities to convex hulls
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Criterion
open Finset
open Replication.FiniteBudget
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
variable {N : ℕ} {w : I → J → ℕ} {q : J → ℕ}
set_option maxHeartbeats 900000

def counts (x : J → ℕ) : J → ℝ := fun j => x j
def ray (x : J → ℕ) : J → ℝ := (cost x : ℝ)⁻¹ • counts x
def others (w : I → J → ℕ) (q : J → ℕ) (i : I) : Set (J → ℝ) :=
  insert (ray q) ((fun k => ray (w k)) '' {j | i ≠ j})

def Geometric (N : ℕ) (w : I → J → ℕ) (q : J → ℕ) :=
  (∀ i, 0 < cost (w i) ∧ cost (w i) ≤ N) ∧ N < cost q ∧
  (∀ p : Finset J, ∃ x ∈ D w q, oddSet x = p) ∧
  (∀ x, counts x ∈ convexHull ℝ (counts '' D w q) → x ∈ D w q) ∧
  (∀ i, ray (w i) ∉ convexHull ℝ (others w q i))

def evalF (f : J → ℝ) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, x j * f j
  map_add' := by simp [add_mul, sum_add_distrib]
  map_smul' := by simp [mul_assoc, Finset.mul_sum]

theorem eval_counts (f : J → ℝ) (x : J → ℕ) : evalF f (counts x) = total f x := rfl

def coeff (f : StrongDual ℝ (J → ℝ)) : J → ℝ :=
  fun j => f (Pi.single j 1)

theorem decompose (f : StrongDual ℝ (J → ℝ)) (x : J → ℕ) :
    total (coeff f) x = f (counts x) := by
  conv => rhs; rw [pi_eq_sum_univ' (counts x)]
  simp only [map_sum, map_smul,smul_eq_mul,coeff,total,counts]

theorem hull_iff {A : Set (J → ℕ)} (h : A.Finite) (x : J → ℕ) :
    Hull A x ↔ counts x ∈ convexHull ℝ (counts '' A) := by
  constructor
  · intro hx
    by_contra ne
    obtain ⟨f,t,a,b⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((h.image counts).isCompact_convexHull ℝ).isClosed ne
    rw [←decompose] at a
    exact a.not_ge (hx (coeff f) t (fun y hy => by
      rw [decompose]; exact (b _ (subset_convexHull ℝ _ ⟨y,hy,rfl⟩)).le))
  intro hx f t b
  have hsub : counts '' A ⊆ {z | t ≤ evalF f z} := by
    rintro _ ⟨y,hy,rfl⟩
    exact b y hy
  exact convexHull_min hsub (convex_halfSpace_ge (evalF f).isLinear t) hx

theorem join_ray (g : J → ℝ) (x : J → ℕ) (p : 0 < cost x) :
    0 < evalF g (ray x) ↔ 0 < total g x := by
  rw [ray,map_smul,smul_eq_mul,eval_counts]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (by exact_mod_cast p))

theorem expose_norm (f : StrongDual ℝ (J → ℝ)) (r : ℝ) (x : J → ℕ)
    (p : 0 < cost x) :
    total (fun j => coeff f j - r) x = (f (ray x) - r) * cost x := by
  have nz : (cost x : ℝ) ≠ 0 := by exact_mod_cast p.ne'
  rw [total_shift,decompose,ray,map_smul,smul_eq_mul,sub_mul,
    mul_comm ((cost x:ℝ)⁻¹ * _), ←mul_assoc,mul_inv_cancel₀ nz,one_mul]

theorem primal_iff : Config N w q ↔ Geometric N w q := by
  constructor
  · rintro ⟨legal,top,cover,empty,g,zero,cross,win⟩
    refine ⟨legal,top,cover,fun x h => empty x ((hull_iff (finD w q) x).mpr h),?_⟩
    intro i mem
    have sub : others w q i ⊆ {z | 0 < evalF (g i) z} := by
      rintro z (rfl|⟨j,ne,rfl⟩)
      · exact (join_ray _ _ (by omega)).mpr (win i)
      exact (join_ray _ _ (legal j).1).mpr (cross i j ne)
    have gt : 0 < evalF (g i) (ray (w i)) :=
      convexHull_min sub (convex_halfSpace_gt (evalF (g i)).isLinear 0) mem
    exact ((join_ray _ _ (legal i).1).mp gt).ne' (zero i)
  rintro ⟨legal,top,cover,empty,ext⟩
  have test (i : I) : ∃ g : J → ℝ, total g (w i) = 0 ∧
      (∀ j, i ≠ j → 0 < total g (w j)) ∧ 0 < total g q := by
    have fin : (others w q i).Finite :=
      ((Set.toFinite _).image (fun j => ray (w j))).insert _
    obtain ⟨f,t,a,b⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      (fin.isCompact_convexHull ℝ).isClosed (ext i)
    let g := fun j => coeff f j - f (ray (w i))
    have win (x) (p : 0 < cost x) (mem : ray x ∈ others w q i) : 0 < total g x := by
      unfold g
      rw [expose_norm f _ x p]
      exact mul_pos (sub_pos.mpr (a.trans (b _ (subset_convexHull ℝ _ mem)))) (by exact_mod_cast p)
    refine ⟨g,?_,fun j ne => win _ (legal j).1 (Or.inr ⟨j,ne,rfl⟩),win q (by omega) (Or.inl rfl)⟩
    unfold g
    rw [expose_norm _ _ _ (legal i).1,sub_self,zero_mul]
  choose g h using test
  exact ⟨legal,top,cover,fun x h => empty x ((hull_iff (finD w q) x).mp h),
    g,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩

variable [Nontrivial I]

theorem characterization (N : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v) ↔ (∃ w : I → J → ℕ, ∃ q, Geometric N w q) := by
  simp_rw [← primal_iff]
  exact global_equivalence N size

theorem deadline (N R : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v ∧ ExitBy R v) ↔
    (∃ w : I → J → ℕ, ∃ q, Geometric N w q ∧ cost q ≤ R) := by
  simp_rw [← primal_iff]
  exact by_cost N R size

theorem next_cost (N : ℕ) (size : Fintype.card I + 2 = 2 ^ Fintype.card J) :
    (∃ v : I → J → ℝ, Critical N v ∧ ExitBy (N+1) v) ↔
    (∃ w : I → J → ℕ, ∃ q, Geometric N w q ∧ cost q = N+1) := by
  simp_rw [← primal_iff]
  exact immediate N size

#print axioms characterization
#print axioms deadline
#print axioms next_cost
end Graviterra.Criterion


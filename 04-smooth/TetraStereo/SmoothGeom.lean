module
public import TetraStereo.SmoothRigid
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Graviterra · The three examples as actual nonnegative count vectors

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The definitions of the parity criterion agree with Config and Primal in 04-parity.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Criterion
open Finset Replication.FiniteBudget
variable {I J : Type} [Fintype J]
def D (w : I → J → ℕ) (q : J → ℕ) : Set (J → ℕ) := {x | x = 0 ∨ x = q ∨ ∃ i, x = w i}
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
theorem join_ray (g : J → ℝ) (x : J → ℕ) (p : 0 < cost x) :
    0 < evalF g (ray x) ↔ 0 < total g x := by
  rw [ray,map_smul,smul_eq_mul,eval_counts]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (by exact_mod_cast p))


end Graviterra.Criterion
namespace Graviterra.Models
open Replication.FiniteBudget Replication.Descent
open Replication.Fourteen (P ones len length4)
open Graviterra.Criterion (Geometric counts ray others evalF eval_counts join_ray)
open Finset

def natPt (x : P) : Fin 4 → ℕ := fun j => (x j).toNat
def intPt (x : Fin 4 → ℕ) : P := fun j => x j
def w (k : Fin 3) (i : Fin 14) := natPt (contact k i)

lemma inverse {x : P} {k} (hx : x ∈ D k) : intPt (natPt x) = x := by
  funext j
  exact Int.toNat_of_nonneg (digit_bound k _ hx j).1

lemma retraction (x) : natPt (intPt x) = x := by funext j; simp [natPt,intPt]

lemma member (k : Fin 3) (x) :
    x ∈ Criterion.D (w k) (natPt q) ↔ intPt x ∈ D k := by
  constructor
  · rintro (rfl|rfl|⟨i,rfl⟩)
    · exact zero_mem k
    · rw [inverse (top_mem k)]
      exact top_mem k
    unfold w
    rw [inverse (contact_mem k i)]
    exact contact_mem k i
  intro h
  rcases decompose h with ⟨i,e⟩|e|e
  · exact Or.inr (Or.inr ⟨i, (retraction x).symm.trans (congrArg natPt e)⟩)
  · exact Or.inr (Or.inl ((retraction x).symm.trans (congrArg natPt e)))
  · exact Or.inl ((retraction x).symm.trans (congrArg natPt e))

lemma cost_cast (x) : (cost x : ℤ) = len (intPt x) := by
  simp [cost,length4,intPt,Fin.sum_univ_succ,add_assoc]

lemma total_cast (a : P) (x : Fin 4 → ℕ) :
    total (fun i => (a i : ℝ)) x = (value a (intPt x) : ℝ) := by
  simp [total,value,intPt,mul_comm]

lemma coverage (k : Fin 3) (p : Finset (Fin 4)) :
    ∃ x ∈ Criterion.D (w k) (natPt q), oddSet x = p := by
  let v : P := fun j => if j ∈ p then 1 else 0
  obtain ⟨y,hy,h⟩ := cover k v
  refine ⟨natPt y,(member _ _).mpr (by rw [inverse hy]; exact hy),?_⟩
  ext j
  have pos := (digit_bound k y hy j).1
  have e : v j = ((natPt y j % 2 : ℕ) : ℤ) := by
    have eq := h j
    have hv : v j % 2 = v j := by unfold v; split <;> decide
    rw [hv] at eq
    simpa [natPt,Int.toNat_of_nonneg pos] using eq
  simp only [oddSet,mem_filter,mem_univ,true_and]
  by_cases hp : j ∈ p <;> simp [hp,v] at e ⊢ <;> omega

lemma empty_real (k : Fin 3) (x) :
    counts x ∈ convexHull ℝ (counts '' Criterion.D (w k) (natPt q)) →
    x ∈ Criterion.D (w k) (natPt q) := by
  intro hx
  apply (member _ _).mpr
  apply (empty_hull k _).mp
  intro a b ok
  have sub : counts '' Criterion.D (w k) (natPt q) ⊆
      {z | evalF (fun i => (a i : ℝ)) z ≤ (b:ℝ)} := by
    rintro _ ⟨y,hy,rfl⟩
    change total (fun i => (a i : ℝ)) y ≤ (b:ℝ)
    rw [total_cast]
    exact_mod_cast ok _ ((member _ _).mp hy)
  have r : evalF (fun i => (a i : ℝ)) (counts x) ≤ (b:ℝ) :=
    convexHull_min sub (convex_halfSpace_le (evalF _).isLinear _) hx
  rw [eval_counts,total_cast] at r
  exact_mod_cast r

theorem geometric (k : Fin 3) : Geometric 29 (w k) (natPt q) := by
  have legal (i) : 0 < cost (w k i) ∧ cost (w k i) ≤ 29 := by
    have e := cost_cast (w k i)
    unfold w at *
    rw [inverse (contact_mem k i)] at e
    have := ((costs k).2.2 i).2
    omega
  have top : 29 < cost (natPt q) := by
    have e := cost_cast (natPt q)
    rw [inverse (top_mem k),(costs k).1] at e
    omega
  refine ⟨legal,top,coverage k,empty_real k,?_⟩
  intro i mem
  let f := fun j => (gain k i j : ℝ)
  have sub : others (w k) (natPt q) i ⊆ {z | 0 < evalF f z} := by
    rintro _ (rfl|⟨j,ne,rfl⟩)
    · apply (join_ray _ _ (by omega)).mpr
      unfold f
      rw [total_cast,inverse (top_mem k)]
      exact_mod_cast win_q k i
    apply (join_ray _ _ (legal j).1).mpr
    unfold f w
    rw [total_cast,inverse (contact_mem k j)]
    exact_mod_cast cross k i j ne
  have r : 0 < evalF f (ray (w k i)) :=
    convexHull_min sub (convex_halfSpace_gt (evalF f).isLinear 0) mem
  have z := (join_ray _ _ (legal i).1).mp r
  unfold f w at z
  rw [total_cast,inverse (contact_mem k i),zero] at z
  simp at z

#print axioms geometric

end Graviterra.Models

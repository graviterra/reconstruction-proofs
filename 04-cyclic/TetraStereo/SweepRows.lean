module
public import TetraStereo.SweepDefs
public import TetraStereo.Roots
public import TetraStereo.Sign
public import TetraStereo.Generic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# Graviterra · Moving a single evaluation on a polynomial cone
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset
open scoped Classical Polynomial
open Polynomial (C X)
variable {d n : ℕ} {S : Finset ℕ}
set_option maxHeartbeats 850000

abbrev Test := ℝ[X] →ₗ[ℝ] ℝ

def node (i : ℕ) : Test where
  toFun f := f.eval (i:ℝ)
  map_add' f g := by simp
  map_smul' r f := by simp [Polynomial.smul_eq_C_mul]

def g (S : Finset ℕ) := ∏ j ∈ S, (X - C (j:ℝ))

lemma deg (S : Finset ℕ) : (g S).natDegree = S.card := by
  unfold g
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]

lemma root (S : Finset ℕ) (i : ℕ) :
    node i (g S) = ∏ j ∈ S, ((i:ℝ)-j) := by
  simp [node,g,Polynomial.eval_prod]

lemma zeros (S : Finset ℕ) (i : ℕ) : node i (g S) = 0 ↔ i ∈ S := by
  rw [root]
  simp [prod_eq_zero_iff,sub_eq_zero]

lemma positive {S : Finset ℕ} (sub : S ⊆ range n) : 0 < node n (g S) := by
  rw [root]
  exact prod_pos (fun i hi => sub_pos.mpr (Nat.cast_lt.mpr (mem_range.mp (sub hi))))

lemma root_bound {f : ℝ[X]} (vanish : ∀ i ∈ S, node i f = 0) (nz : f ≠ 0) :
    S.card ≤ f.natDegree := by
  let Z := S.image (fun i : ℕ => (i:ℝ))
  have inj : Function.Injective (fun i : ℕ => (i:ℝ)) := Nat.cast_injective
  have roots : Z.val ⊆ f.roots := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ Z from hx)
    exact (Polynomial.mem_roots nz).mpr (vanish i hi)
  exact (card_image_of_injective S inj).symm.trans_le
    (Polynomial.card_le_degree_of_subset_roots roots)

lemma degScale (a : ℝ) {f : ℝ[X]} (hf : f.natDegree ≤ d) : (a • f).natDegree ≤ d := by
  rw [Polynomial.smul_eq_C_mul]
  exact (Polynomial.natDegree_C_mul_le _ _).trans hf

lemma proportional {f : ℝ[X]} (hf : f.natDegree ≤ S.card)
    (vanish : ∀ i ∈ S, node i f = 0) : ∃ a : ℝ, f = a • g S := by
  let a := f.coeff S.card
  have leading : (g S).coeff S.card = 1 := by
    have h : (g S).Monic := Polynomial.monic_prod_X_sub_C (fun i : ℕ => (i:ℝ)) _
    simpa only [Polynomial.Monic,Polynomial.leadingCoeff,deg] using h
  refine ⟨a,sub_eq_zero.mp ?_⟩
  by_contra ne
  have bottom := root_bound (S:=S) (f:=f-a • g S)
    (fun i hi => by rw [map_sub,map_smul,vanish i hi,(zeros S i).mpr hi,smul_zero,sub_self]) ne
  have top := (Polynomial.natDegree_sub_le f (a • g S)).trans
    (max_le hf (degScale a (deg S).le))
  apply (Polynomial.leadingCoeff_ne_zero.mpr ne)
  rw [Polynomial.leadingCoeff,le_antisymm top bottom,Polynomial.coeff_sub,
    Polynomial.smul_eq_C_mul,Polynomial.coeff_C_mul,leading,mul_one,sub_self]

def row (n : ℕ) (L : Test) (i : ℕ) : Test := if i = n then L else node i

def admissible (d n : ℕ) (L : Test) (S : Finset ℕ) : Prop :=
  ∃ f : ℝ[X], f.natDegree ≤ d ∧ (∀ i ∈ S, row n L i f = 0) ∧
    ∀ i ∈ range (n+1), i ∉ S → 0 < row n L i f

def pool (d n : ℕ) (L : Test) :=
  ((range (n+1)).powersetCard d).filter (admissible d n L)

lemma mem_pool {L : Test} :
    S ∈ pool d n L ↔ S ⊆ range (n+1) ∧ S.card = d ∧ admissible d n L S := by
  simp only [pool,mem_filter,mem_powersetCard,and_assoc]

def generic (d n : ℕ) (L : Test) : Prop :=
  ∀ R ∈ (range n).powersetCard d, L (g R) ≠ 0

lemma old {S : Finset ℕ} (sub : S ⊆ range (n+1)) (omitN : n ∉ S) : S ⊆ range n := by
  intro i hi
  have l := mem_range.mp (sub hi)
  have ne : i ≠ n := fun e => omitN (e ▸ hi)
  exact mem_range.mpr (by omega)

lemma oldErase {S : Finset ℕ} (sub : S ⊆ range (n+1)) : S.erase n ⊆ range n :=
  old ((erase_subset _ _).trans sub) (notMem_erase _ _)

lemma independent {L : Test} (gen : generic d n L)
    {T : Finset ℕ} (sub : T ⊆ range (n+1)) (card : T.card = d+1)
    {f : ℝ[X]} (df : f.natDegree ≤ d) (zero : ∀ i ∈ T, row n L i f = 0) : f = 0 := by
  have gone : ∀ i ∈ T.erase n, node i f = 0 := by
    intro i hi
    simpa only [row,ite_eq_right (mem_erase.mp hi).1] using zero _ (mem_erase.mp hi).2
  by_cases mem : n ∈ T
  · have cs : (T.erase n).card = d := by rw [card_erase_of_mem mem,card];omega
    obtain ⟨a,eq⟩ := proportional (df.trans_eq cs.symm) gone
    have z := zero n mem
    rw [row,ite_eq_left rfl,eq,map_smul,smul_eq_mul,mul_eq_zero] at z
    have h := z.resolve_right (gen _ (mem_powersetCard.mpr ⟨oldErase sub,cs⟩))
    rw [eq,h,zero_smul]
  by_contra ne
  have bound := (root_bound gone ne).trans df
  rw [erase_eq_of_notMem mem,card] at bound
  omega

def modified (L : Test) (T : Finset ℕ) :=
  L (g T) • (X * g T) - L (X * g T) • g T

lemma modDeg (L : Test) (T : Finset ℕ) : (modified L T).natDegree ≤ T.card+1 := by
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · apply degScale
    rw [Polynomial.natDegree_X_mul ((show (g T).Monic from
      Polynomial.monic_prod_X_sub_C (fun i : ℕ => (i:ℝ)) _).ne_zero),deg]
  apply degScale
  rw [deg]; omega

lemma modRoot (L : Test) (T : Finset ℕ) (i : ℕ) :
    node i (modified L T) =
      ((i:ℝ) * L (g T) - L (X*g T)) * node i (g T) := by
  rw [modified,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have m : node i (X*g T) = (i:ℝ) * node i (g T) := by simp [node]
  rw [m];ring

lemma modFormula (L : Test) (T : Finset ℕ) {i : ℕ} (out : i ∉ T) :
    node i (modified L T) = -(L (g (insert i T))) * node i (g T) := by
  have form : g (insert i T) = X*g T - (i:ℝ) • g T := by
    simp only [g,prod_insert out,sub_mul,Polynomial.smul_eq_C_mul]
  rw [modRoot,form,map_sub,map_smul,smul_eq_mul,neg_sub]

def generator (n : ℕ) (L : Test) (S : Finset ℕ) :=
  if n ∈ S then modified L (S.erase n) else g S

lemma genDegree (L : Test) (S : Finset ℕ) (n : ℕ) :
    (generator n L S).natDegree ≤ S.card := by
  unfold generator
  split
  · rename_i h
    exact (modDeg _ _).trans_eq (card_erase_add_one h)
  exact (deg S).le

lemma genZero (L : Test) (S : Finset ℕ) {i : ℕ} (hi : i ∈ S) :
    row n L i (generator n L S) = 0 := by
  by_cases e : i = n
  · subst i
    simp [row,generator,hi,modified,mul_comm]
  rw [row,ite_eq_right e,generator]
  split
  · rw [modRoot,(zeros _ _).mpr (mem_erase.mpr ⟨e,hi⟩),mul_zero]
  exact (zeros _ _).mpr hi

end Graviterra.Sweep
end

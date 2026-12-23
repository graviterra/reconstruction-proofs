module
public import TetraStereo.Prefix
import Mathlib.Tactic.Linarith

/-!
# Graviterra · Concatenation on an arbitrary induced cut
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]

def induced (G : Graph I) (S : Finset I) : Graph S where
  q i j := G.q i j
  symm _ _ := G.symm _ _
  diag _ := G.diag _

def onSet (S : Finset I) {α : Type*} (f : I → α) (i : S) := f i

def costs (G : Graph I) (r : I → ℕ) (S : Finset I) (M : I → ℝ) (j : I) : ℝ :=
  1 + (r j:ℝ) + ∑ i ∈ S, (G.q j i:ℝ) * M i

def capAt (S : Finset I) (M t : I → ℝ) (l : ℝ) (i : I) :=
  if i ∈ S then M i else l * t i

omit [Fintype I] in
theorem sum_set (S : Finset I) (x : I → ℝ) :
    ∑ i ∈ S, x i = ∑ i : S, x i := by
  rw [← sum_attach S x]
  rfl

theorem split_sum (S : Finset I) (x : I → ℝ) :
    ∑ i, x i = (∑ i : S, x i) + ∑ j : ↥(Sᶜ), x j := by
  rw [← sum_add_sum_compl S x, sum_set S x, sum_set Sᶜ x]

private theorem splice (S : Finset I) (f : S → ℕ) (g : ↥(Sᶜ) → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ r : I → ℕ, Function.Injective r ∧
      (∀ i j : S, r i < r j ↔ f i < f j) ∧
      (∀ i j : ↥(Sᶜ), r i < r j ↔ g i < g j) ∧
      ∀ (i : S) (j : ↥(Sᶜ)), r i < r j := by
  let m := univ.sup f + 1
  let r : I → ℕ := fun i => if h : i ∈ S then f ⟨i,h⟩ else m + g ⟨i,mem_compl.mpr h⟩
  have l (i : S) : r i = f i := dite_eq_left i.property
  have u (j : ↥(Sᶜ)) : r j = m + g j := dite_eq_right (mem_compl.mp j.property)
  have gap (i : S) (j : ↥(Sᶜ)) : r i < r j := by
    rw [l,u]
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f:=f) (mem_univ i))) (Nat.le_add_right m _)
  refine ⟨r,?_,fun i j => by rw [l,l],fun i j => by rw [u,u,Nat.add_lt_add_iff_left],gap⟩
  intro a b hab
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact congrArg Subtype.val (hf ((l ⟨a,ha⟩).symm.trans (hab.trans (l ⟨b,hb⟩))))
  · exact ((gap ⟨a,ha⟩ ⟨b,mem_compl.mpr hb⟩).ne hab).elim
  · exact ((gap ⟨b,hb⟩ ⟨a,mem_compl.mpr ha⟩).ne hab.symm).elim
  · exact congrArg Subtype.val (hg (Nat.add_left_cancel
      ((u ⟨a,mem_compl.mpr ha⟩).symm.trans (hab.trans (u ⟨b,mem_compl.mpr hb⟩)))))
theorem assembled (G : Graph I) (r : I → ℕ) (S : Finset I) (M t : I → ℝ)
    (s : I → ℕ) (l : ℝ) (nl : 0 ≤ l)
    (left : Law (induced G S) (onSet S r) (onSet S M))
    (right : Law (induced G Sᶜ) (onSet Sᶜ s) (onSet Sᶜ t))
    (test : ∀ j ∉ S, costs G r S M j ≤ l * (1 + (s j:ℝ))) :
    Law G r (capAt S M t l) := by
  obtain ⟨A,instA,p,f,np,one,hf,bfirst⟩ := left
  obtain ⟨B,instB,q,g,nq,two,hg,blast⟩ := right
  let X (a : A) (i : S) : ℝ := loaded (induced G S) (onSet S r) (f a) i
  let Y (b : B) (j : ↥(Sᶜ)) : ℝ := loaded (induced G Sᶜ) (onSet Sᶜ s) (g b) j
  let Q := (induced G Sᶜ).q
  let R := fun (j : ↥(Sᶜ)) (i : S) => G.q j i
  have pay (j : ↥(Sᶜ)) : (1 + (r j:ℝ)) + (∑ i : S, (R j i:ℝ) * M i) ≤ l * (1 + (s j:ℝ)) := by
    have h := test j (mem_compl.mp j.property)
    rw [costs, sum_set] at h
    exact h
  obtain ⟨Z,law,bound⟩ := cut_order p q one nq X Y (onSet S M) (onSet Sᶜ t)
    bfirst blast g Q R (fun j => 1+(r j:ℝ)) (fun j => 1+(s j:ℝ))
    (fun b j => recurrence (induced G Sᶜ) (onSet Sᶜ s) (g b) j) l nl pay
  choose F inj ll rr lr using fun a b => splice S (f a) (g b) (hf a) (hg b)
  let C (a : A) (b : B) (i : I) : ℝ := loaded G r (F a b) i
  have pre (a b) (i : S) : C a b i = X a i := by
    induction i using (measure (f a)).wf.induction with
    | h i ih =>
      unfold C X
      rw [recurrence,recurrence (induced G S),split_sum S]
      have hz : ∑ k : ↥(Sᶜ), (if F a b k < F a b i then (G.q i k:ℝ) * loaded G r (F a b) k else 0) = 0 :=
        sum_eq_zero fun k _ => ite_eq_right (not_lt.mpr (lr a b i k).le)
      rw [hz,add_zero]
      apply congrArg ((1+(r i:ℝ)) + ·)
      apply sum_congr rfl
      intro k _
      simp only [ll]
      split
      · rename_i hk
        exact congrArg ((G.q i k:ℝ) * ·) (ih _ hk)
      · rfl
  have post (a b) (j : ↥(Sᶜ)) : C a b j = Z a b j := by
    induction j using (measure (g b)).wf.induction with
    | h j ih =>
      unfold C
      rw [recurrence,split_sum S,law,←add_assoc]
      congr 1
      · congr 1
        apply sum_congr rfl
        intro k _
        rw [ite_eq_left (lr a b k j)]
        exact congrArg ((G.q j k:ℝ) * ·) (pre a b k)
      apply sum_congr rfl
      intro k _
      simp only [rr]
      split
      · rename_i hk
        exact congrArg ((G.q j k:ℝ) * ·) (ih _ hk)
      · rfl
  refine ⟨B × A, inferInstance,fun z => q z.1 * p z.2,fun z => F z.2 z.1,
    fun _ => mul_nonneg (nq _) (np _),?_,fun _ => inj _ _,?_⟩
  · simp only [Fintype.sum_prod_type, ←mul_sum,one,mul_one,two]
  intro i
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum]
  change (∑ b, q b * ∑ a, p a * C a b i) ≤ _
  unfold capAt
  split
  · rename_i hi
    simp_rw [show ∀ a b, C a b i = X a ⟨i,hi⟩ from fun a b => pre a b ⟨i,hi⟩,←sum_mul,two,one_mul]
    exact bfirst ⟨i,hi⟩
  rename_i hi
  simp_rw [show ∀ a b, C a b i = Z a b ⟨i,mem_compl.mpr hi⟩ from fun a b => post a b ⟨i,mem_compl.mpr hi⟩]
  exact bound ⟨i,mem_compl.mpr hi⟩

#print axioms assembled

end Graviterra.Delay.Prefix

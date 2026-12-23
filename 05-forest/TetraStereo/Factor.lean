module
public import TetraStereo.Both
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Graviterra · Product probabilities for positive-edge orientations
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]


variable {G : Graph I} {L w : I → I → ℝ} {d x : I → ℝ} {i j : I}


omit [Fintype I] in
private lemma unchanged (w : I → I → ℝ) (i j : I) (D : Finset (I × I))
    (a : (i,j) ∉ D) (b : (j,i) ∉ D) :
    (∏ e ∈ D, turn w i j 1 e.1 e.2) = ∏ e ∈ D, w e.1 e.2 := by
  apply prod_congr rfl
  rintro ⟨u,v⟩ h
  have h1 : ¬ (u = i ∧ v = j) := fun ⟨e,f⟩ => a (by rwa [←e,←f])
  have h2 : ¬ (u = j ∧ v = i) := fun ⟨e,f⟩ => b (by rwa [←e,←f])
  simp [turn,h1,h2]

omit [Fintype I] in
private lemma on_side (w : I → I → ℝ) (i j : I) (D : Finset (I × I))
    (a : (i,j) ∈ D) (b : (j,i) ∉ D) :
    w i j * (∏ e ∈ D, turn w i j 1 e.1 e.2) +
      w j i * (∏ e ∈ D, turn w j i 1 e.1 e.2) = ∏ e ∈ D, w e.1 e.2 := by
  have ne : i ≠ j := by
    rintro rfl
    exact b a
  have na := notMem_erase (i,j) D
  have nb : (j,i) ∉ D.erase (i,j) := fun h => b (mem_erase.mp h).2
  rw [←mul_prod_erase D (fun e => turn w i j 1 e.1 e.2) a,
      ←mul_prod_erase D (fun e => turn w j i 1 e.1 e.2) a,
      ←mul_prod_erase D (fun e => w e.1 e.2) a,unchanged w i j _ na nb]
  simp [turn,ne]

omit [Fintype I] in
private lemma factor (w : I → I → ℝ) (i j : I) (one : w i j + w j i = 1)
    (D : Finset (I × I)) (dir : ∀ e ∈ D, e.swap ∉ D) :
    w i j * (∏ e ∈ D, turn w i j 1 e.1 e.2) +
      w j i * (∏ e ∈ D, turn w j i 1 e.1 e.2) = ∏ e ∈ D, w e.1 e.2 := by
  by_cases a : (i,j) ∈ D
  · exact on_side w i j D a (dir _ a)
  by_cases b : (j,i) ∈ D
  · rw [add_comm]
    exact on_side w j i D b a
  rw [unchanged _ _ _ _ a b,unchanged _ _ _ _ b a,←add_mul,one,one_mul]

theorem Independent.merge {y z : I → ℝ}
    (ha : Independent G y (turn w i j 1)) (hb : Independent G z (turn w j i 1))
    (na : 0 ≤ w i j) (nb : 0 ≤ w j i) (one : w i j + w j i = 1)
    (cost : ∀ k, w i j * y k + w j i * z k ≤ x k) : Independent G x w := by
  obtain ⟨A,instA,p,f,np,mp,hf,ca,fa⟩ := ha
  obtain ⟨B,instB,q,g,nq,mq,hg,cb,fb⟩ := hb
  refine ⟨A ⊕ B, inferInstance,Sum.elim (fun a => w i j * p a) (fun b => w j i * q b),
    Sum.elim f g,?_,?_,?_,?_,?_⟩
  · rintro (a|b)
    · exact mul_nonneg na (np a)
    exact mul_nonneg nb (nq b)
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,←mul_sum,mp,mq,mul_one,one]
  · rintro (a|b)
    · exact hf a
    exact hg b
  · intro k
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,←mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ca k) na)
      (mul_le_mul_of_nonneg_left (cb k) nb)).trans (cost k)
  intro D hd
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,←mul_sum]
  refine Eq.trans ?_ (factor w i j one D (fun e h => (hd e h).2))
  exact congrArg₂ (· + ·) (congrArg (w i j * ·) (fa D hd)) (congrArg (w j i * ·) (fb D hd))

#print axioms Independent.merge

end Graviterra.Delay.Prefix

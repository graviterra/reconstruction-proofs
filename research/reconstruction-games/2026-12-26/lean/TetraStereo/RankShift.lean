module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose

@[expose] public section
/-!
# Graviterra · Choosing simultaneous shifts without determinants

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

At a fixed nonzero frequency at most one value of a new diagonal parameter
can destroy injectivity. The number of frequencies is strictly smaller than
the number of possible shifts.
-/
namespace Graviterra.Rank
open Finset
variable {n : ℕ} {C : Type} [Field C]

def Regular (A : Fin n → Fin n → C) : Prop :=
  ∀ v : Fin n → C, (∀ i, ∑ j, A i j * v j = 0) → ∀ j, v j = 0

private theorem normalize (A : Fin (n+1) → Fin (n+1) → C)
    (h : Regular (fun i j : Fin n => A i.succ j.succ)) (bad : ¬Regular A) :
    ∃ v : Fin n → C, ∀ i, A i 0 + ∑ j : Fin n, A i j.succ * v j = 0 := by
  unfold Regular at bad
  push Not at bad
  obtain ⟨w,hw,j,hj⟩ := bad
  have h0 : w 0 ≠ 0 := by
    intro hz
    have hh : ∀ j : Fin n, w j.succ = 0 :=
      h (fun j => w j.succ) fun i => by
        simpa only [Fin.sum_univ_succ,hz,mul_zero,zero_add] using hw i.succ
    exact hj (by cases j using Fin.cases with
      | zero => exact hz
      | succ j => exact hh j)
  refine ⟨fun j => w j.succ / w 0,fun i => ?_⟩
  simp only [← mul_div_assoc, ← sum_div]
  rw [← neg_eq_iff_add_eq_zero, eq_div_iff h0, neg_mul, neg_eq_iff_add_eq_zero]
  simpa only [Fin.sum_univ_succ] using hw i

private theorem unique (A B : Fin (n+1) → Fin (n+1) → C)
    (h : Regular (fun i j : Fin n => A i.succ j.succ))
    (e : ∀ i : Fin n, ∀ j, A i.succ j = B i.succ j)
    (f : ∀ j : Fin n, A 0 j.succ = B 0 j.succ)
    (ha : ¬Regular A) (hb : ¬Regular B) : A 0 0 = B 0 0 := by
  have h' : Regular (fun i j : Fin n => B i.succ j.succ) := by
    simpa only [← e] using h
  obtain ⟨v,hv⟩ := normalize A h ha
  obtain ⟨w,hw⟩ := normalize B h' hb
  have veq : v = w := by
    have hh : ∀ i, (v i - w i) = 0 := by
      apply h (fun i => v i - w i)
      intro i
      simp only [mul_sub,sum_sub_distrib,e]
      have eq := hv i.succ
      simp only [e] at eq
      exact sub_eq_zero.mpr (add_left_cancel (eq.trans (hw i.succ).symm))
    exact funext (fun i => sub_eq_zero.mp (hh i))
  have h0 := hv 0
  simp only [f,veq] at h0
  exact add_right_cancel (h0.trans (hw 0).symm)

theorem diagonal {S : Type} [Finite S] [Zero S] (A : S → Fin n → Fin n → S → C)
    (hd : ∀ k, k ≠ 0 → ∀ i, Function.Injective (A k i i))
    (ho : ∀ k, ∀ i j, i ≠ j → ∀ s t, A k i j s = A k i j t) :
    ∃ s : Fin n → S, ∀ k, k ≠ 0 → Regular (fun i j => A k i j (s i)) := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ _ _ j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih (fun k i j => A k i.succ j.succ)
      (fun k hk i => hd k hk i.succ)
      (fun k i j h => ho k i.succ j.succ (fun e => h (Fin.succ_injective _ e)))
    let M := fun t k (i j : Fin (n+1)) => A k i j (Fin.cons t s i)
    suffices ∃ t, ∀ k, k ≠ 0 → Regular (M t k) by
      obtain ⟨t,ht⟩ := this
      exact ⟨Fin.cons t s,ht⟩
    by_contra! bad
    choose k hk bk using bad
    have inj : Function.Injective k := by
      intro a b hab
      have nb := bk b
      rw [← hab] at nb
      have eq := unique (M a (k a)) (M b (k a)) (n := n)
        (by simpa only [M,Fin.cons_succ] using hs (k a) (hk a))
        (by intro i j; simp only [M,Fin.cons_succ])
        (fun j => ho (k a) 0 j.succ (Fin.succ_ne_zero j).symm _ _)
        (bk a) nb
      exact hd (k a) (hk a) 0 (by simpa only [M,Fin.cons_zero] using eq)
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective inj 0
    exact hk a ha

end Graviterra.Rank

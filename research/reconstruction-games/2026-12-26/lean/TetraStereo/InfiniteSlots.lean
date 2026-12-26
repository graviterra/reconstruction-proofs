module
public import TetraStereo.InfiniteUpper
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Fintype.Prod
/-! # Graviterra · Cyclic slots for exact multiple covers and balanced losses

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

variable {r q : ℕ}

theorem slots (hn : 0 < n) (h : r*m ≤ n*q) :
    ∃ z : Fin n → Fin r → ℕ, (∀ i, ∑ a, z a i = m) ∧
      (∀ a, ∑ i, z a i ≤ q) ∧ (m ≤ n → ∀ a i, z a i ≤ 1) := by
  let w := fun i : Fin r × Fin m => i.1.val*m+i.2.val
  let s := fun i => (⟨w i % n,Nat.mod_lt _ hn⟩ : Fin n)
  have h₁ (i : Fin r × Fin m) : w i < r*m := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right m i.1.isLt)
    unfold w;rw [Nat.succ_mul];omega
  have inj : Function.Injective w := by
    intro i j e
    have eq : i.1 = j.1 := by
      apply Fin.ext
      rcases lt_trichotomy i.1.val j.1.val with hh|hh|hh
      · have := Nat.mul_le_mul_right m hh
        rw [Nat.succ_mul] at this;unfold w at e;omega
      · exact hh
      · have := Nat.mul_le_mul_right m hh
        rw [Nat.succ_mul] at this;unfold w at e;omega
    exact Prod.ext eq (Fin.ext (by unfold w at e;rw [eq] at e;omega))
  let z := fun a i => ∑ j, if s (i,j) = a then 1 else 0
  refine ⟨z,fun i => ?_,fun a => ?_,fun hm a i => ?_⟩
  · unfold z;rw [sum_comm];simp
  · let S := univ.filter (fun i => s i = a)
    have he : ∑ i, z a i = S.card := by
      unfold z S
      rw [←Fintype.sum_prod_type (f:=fun i : Fin r × Fin m => if s i = a then 1 else 0)]
      simp
    rw [he]
    have lt (i) (_ : i ∈ S) : w i/n < q :=
      (Nat.div_lt_iff_lt_mul hn).mpr ((h₁ i).trans_le (by rw [Nat.mul_comm q];exact h))
    have ih : Set.InjOn (fun i => w i/n) (S : Set (Fin r × Fin m)) := by
      intro i hi j hj e
      have h₂ : s i = s j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have h₃ : w i % n = w j % n := congrArg Fin.val h₂
      apply inj
      calc
        _ = w i % n + n * (w i/n) := (Nat.mod_add_div _ _).symm
        _ = w j % n + n * (w j/n) := by rw [h₃,show w i/n=w j/n from e]
        _ = _ := Nat.mod_add_div _ _
    rw [←card_image_of_injOn ih]
    exact (card_le_card (show S.image (fun i => w i/n) ⊆ range q from
      fun _ e => by obtain ⟨i,hi,rfl⟩ := mem_image.mp e;exact mem_range.mpr (lt i hi))).trans_eq
        (card_range _)
  · unfold z
    simp only [←sum_filter,sum_const,smul_eq_mul,mul_one]
    apply card_le_one.mpr
    intro j hj b hb
    have he : s (i,j) = s (i,b) := (mem_filter.mp hj).2.trans (mem_filter.mp hb).2.symm
    have eq : i.val*m+j.val ≡ i.val*m+b.val [MOD n] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ eq).eq_of_lt_of_lt
      (j.isLt.trans_le hm) (b.isLt.trans_le hm))

end Graviterra.Capped.Depth

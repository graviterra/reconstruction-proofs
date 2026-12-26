module
public import TetraStereo.FramingInsert
/-! # Graviterra · An arbitrary finite order extension preserves the designated comparisons

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {A : Type*} [Fintype A] {M R B : ℤ}

theorem labels (r : Idx d → Option A → ℤ) (e : Idx k → A) (f : Gaps d k)
    (hr : ∀ i a, |r i a| ≤ R) (hf : ∀ j i, |f j i| ≤ M)
    (hm : 0 < M) (hR : 0 < R) (hb : 0 < B)
    (hg : ∀ i, Function.Injective (fun j : Option (Idx k) => r i (j.map e)))
    (ho : ∀ i (a b : Option (Idx k)), r i (a.map e) < r i (b.map e) → ext f i a < ext f i b) :
    ∃ (q : ℤ) (F : A → Word d), 0 < q ∧ q = Fintype.card A+1 ∧
      (∀ i a b, r i a < r i b → a.elim 0 (fun j => F j i) < b.elim 0 (fun j => F j i)) ∧
      (∀ a i, |F a i| ≤ ((2*q+1)*(4*R+1))*M*B) ∧
      ∀ w, valid B w → (∀ a, score (F a) w ≠ 0) ∧
        Function.Injective (fun a => score (F a) w) ∧
        ∀ j, 0 < score (F (e j)) w ↔ 0 ≤ score (f j) w := by
  have ha (i) (j) : |ext f i j| ≤ M := by
    cases j with
    | none => simpa [ext] using hm.le
    | some j => exact hf j i
  choose Y hy he hY using fun i => insert (r i) (Option.map e) (ext f i) (hr i) (ha i)
    hm hR (hg i) (ho i)
  let q : ℤ := Fintype.card A+1
  let E := Fintype.equivFin A
  let p := fun a => ((E a).val:ℤ)+1
  have hp (a) : 0 < p a ∧ p a ≤ q := by have := (E a).isLt;unfold p q;omega
  have hi : Function.Injective p := fun _ _ h => E.injective (Fin.ext (by simpa [p] using h))
  let F := fun a i => (q*B+1)*Y i (some a)+p a
  have hz (i) : Y i none = 0 := by simpa [ext] using he i none
  refine ⟨q,F,by unfold q;positivity,rfl,fun i a b h => ?_,fun a i => ?_,fun w hw => ?_⟩
  · have e' := hy i a b h
    cases a <;> cases b
    · exact (lt_irrefl _ e').elim
    · rename_i b
      rw [hz] at e'
      exact add_pos (mul_pos (by unfold q;positivity) e') (hp b).1
    · rename_i a
      rw [hz] at e'
      have h' := priority_sign (u:=Y i (some a)) (mul_pos (hp a).1 zero_lt_one)
        (mul_le_mul (hp a).2 (show 1 ≤ B from hb) zero_le_one (by unfold q;positivity))
      simpa only [Option.elim_none,Option.elim_some,F,mul_one] using h'.2.mpr e'
    · exact rank_entry hp hb e' _ _
  · exact (entry hp hb (by positivity) (hY i (some a)) a).trans (le_of_eq (by ring))
  · let s := fun a => score (fun i => Y i (some a)) w
    have eq : (fun a => score (F a) w) = fun a => (q*B+1)*s a + p a*size w := by
      funext a
      simp only [score,F,s,size,mul_sum,add_mul,mul_assoc,sum_add_distrib]
    obtain ⟨h₁,h₂,h₃⟩ := priority_all hp hi hw.2.1 hw.2.2 s
    refine ⟨fun a => by rw [congrFun eq a];exact h₁ a,by rw [eq];exact h₂,fun j => ?_⟩
    have hs : s (e j) = (2*R+1)*score (f j) w := by
      unfold s score
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have H : Y i (some (e j)) = (2*R+1)*f j i := he i (some j)
      simp only [H,mul_assoc]
    rw [congrFun eq (e j),h₃,hs]
    exact mul_nonneg_iff_of_pos_left (by positivity)

end Graviterra.Isolation.Framing

module
public import TetraStereo.DigitsSemi
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


structure Domain (M : Type) [AddCommMonoid M] where
  base : M → ℤ
  valid : M → Prop
  add : Lin base
  semi : Semi valid
  pos (x) : valid x → 0 < base x

inductive Word (S : Domain M) : (M → ℤ) → Prop
| empty : Word S (fun _ => 0)
| push {f g : M → ℤ} (h : Lin f) (b : ∃ C : ℤ, ∀ x, S.valid x → |f x| ≤ C * S.base x)
    (hg : Word S g) : Word S (fun x => f x + S.base x*g x)

namespace Word
variable {S : Domain M} {f g : M → ℤ}

theorem plus (h : Word S f) (k : Word S g) : Word S (fun x => f x + g x) := by
  induction h generalizing g with
  | empty => simpa using k
  | @push a b ha hb hm ih =>
    cases k with
    | empty => simpa using push ha hb hm
    | @push c d hc hd ht =>
      have lin : Lin (fun x => a x+c x) := by
        intro x y
        simp only [ha x y,hc x y]
        ring
      obtain ⟨C,hC⟩ := hb
      obtain ⟨D,hD⟩ := hd
      have hh := push lin (S:=S) ⟨C+D,fun x hx =>
        (abs_add_le _ _).trans (by rw [add_mul];exact add_le_add (hC x hx) (hD x hx))⟩ (ih ht)
      convert hh using 1
      funext x;ring

theorem neg (h : Word S f) : Word S (fun x => -f x) := by
  induction h with
  | empty => simpa using (empty (S:=S))
  | @push a b ha hb _ ih =>
    have lin : Lin (fun x => -a x) := by simpa using ha.scale (-1)
    obtain ⟨c,hc⟩ := hb
    convert push lin (S:=S) ⟨c,fun x hx => by simpa using hc x hx⟩ ih using 1
    funext x;ring

theorem diff (h : Word S f) (k : Word S g) : Word S (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using h.plus k.neg

theorem shift (h : Word S f) : Word S (fun x => S.base x * f x) := by
  simpa using push (f:=fun _ => (0:ℤ)) (by intro _ _;simp) ⟨0,by simp⟩ h

theorem digit (h : Lin f) (b : ∀ x, S.valid x → |f x| ≤ S.base x) : Word S f := by
  simpa using push h ⟨1,by simpa using b⟩ (empty (S:=S))

theorem sum {I : Type} {z : I → M → ℤ} (t : Finset I) (h : ∀ i, Word S (z i)) :
    Word S (fun x => ∑ i ∈ t, z i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using (Word.empty (S:=S))
  | insert i s hi ih => simpa [sum_insert hi] using (h i).plus ih

theorem test [AddMonoid.FG M] (h : Word S f) (k : ℤ) :
    Semi (fun x => S.valid x ∧ k ≤ f x) := by
  induction h generalizing k with
  | empty =>
    by_cases hk : k ≤ 0
    · simpa [hk] using S.semi
    simp [Semi,hk]
  | @push a b ha hb _ ih =>
    obtain ⟨C,hC⟩ := hb
    let U := C+|k|
    let L := Set.Icc (-U) U
    have : Finite L := Set.finite_Icc _ _
    have ss (r : L) := (ih (-(r:ℤ))).both ((ha.minus (S.add.scale r)).lower k)
    apply (Semi.any ss).change
    intro x
    constructor
    · rintro ⟨r,⟨hv,hg⟩,hl⟩
      exact ⟨hv, by linarith [mul_le_mul_of_nonneg_left hg (S.pos _ hv).le]⟩
    rintro ⟨hv,hi⟩
    have pos := S.pos _ hv
    have aux : |a x-k| ≤ U * S.base x := by
      unfold U
      rw [add_mul]
      exact (abs_sub _ _).trans (add_le_add (hC x hv)
        (le_mul_of_one_le_right (abs_nonneg _) (show 1 ≤ S.base x by omega)))
    obtain ⟨h₁,h₂⟩ := abs_le.mp aux
    have ub : -b x ≤ U := le_of_mul_le_mul_right (by linarith) pos
    have lo : -U ≤ U := le_of_mul_le_mul_right (by linarith) pos
    refine ⟨⟨max (-b x) (-U),le_max_right _ _,max_le ub lo⟩,⟨hv,?_⟩,?_⟩
    · change -max (-b x) (-U) ≤ b x
      omega
    · change k ≤ a x - max (-b x) (-U) * S.base x
      rcases max_choice (-b x) (-U) with e|e <;> rw [e] <;> linarith

end Word
end Graviterra.Capped.Digits

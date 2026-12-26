module
public import TetraStereo.DepthBounds
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

def Semi (p : M → Prop) := IsSemilinearSet {x | p x}

namespace Semi
variable {p q : M → Prop} {I : Type}
theorem both (h : Semi p) (g : Semi q) : Semi (fun x => p x ∧ q x) :=
  IsSemilinearSet.inter h g
theorem either (h : Semi p) (g : Semi q) : Semi (fun x => p x ∨ q x) :=
  IsSemilinearSet.union h g
theorem remove (h : Semi p) (g : Semi q) : Semi (fun x => p x ∧ ¬ q x) :=
  IsSemilinearSet.sdiff h g
theorem change (h : Semi p) (e : ∀ x, p x ↔ q x) : Semi q := (funext fun x => propext (e x)) ▸ h
theorem all [AddMonoid.FG M] [Finite I] {p : I → M → Prop} (h : ∀ i, Semi (p i)) :
    Semi (fun x => ∀ i, p i x) := by
  unfold Semi
  rw [Set.ofPred_forall]
  exact IsSemilinearSet.iInter h
theorem any [Finite I] {p : I → M → Prop} (h : ∀ i, Semi (p i)) :
    Semi (fun x => ∃ i, p i x) := by
  unfold Semi
  rw [Set.ofPred_exists]
  exact IsSemilinearSet.iUnion h
theorem exists_right {p : M → N → Prop} (h : Semi (fun x : M × N => p x.1 x.2)) :
    Semi (fun x => ∃ y, p x y) := by
  have g := IsSemilinearSet.image h (AddMonoidHom.fst M N)
  apply (show Semi (fun x => ∃ z : M × N, p z.1 z.2 ∧ z.1 = x) from g).change
  intro x
  exact ⟨fun ⟨z,hz,e⟩ => e ▸ ⟨z.2,hz⟩, fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩⟩
theorem pull [AddMonoid.FG N] (h : Semi p) (f : N →+ M) :
    Semi (fun x => p (f x)) := IsSemilinearSet.preimage h f
end Semi

def Lin (f : M → ℤ) := ∀ x y, f (x+y) = f x + f y

namespace Lin
variable {f g : M → ℤ}
def hom (h : Lin f) : M →+ ℤ where
  toFun := f
  map_add' := h
  map_zero' := by have := h 0 0; simp at this;exact this

theorem lower [AddMonoid.FG M] (h : Lin f) (a : ℤ) : Semi (fun z => a ≤ f z) := by
  have t := isSemilinearSet_setOfPred_eq a (0:ℤ)
    (Int.ofNatHom.toAddMonoidHom.comp (AddMonoidHom.snd M ℕ))
    ((hom h).comp (AddMonoidHom.fst M ℕ))
  have g : Semi (fun z : M × ℕ => a + z.2 = f z.1) := by
    simp only [zero_add] at t
    exact t
  refine (Semi.exists_right (p:=fun x (y:ℕ) => a+y=f x) g).change (fun x => ?_)
  exact ⟨fun ⟨y,e⟩ => by omega,fun e => ⟨(f x-a).toNat,by omega⟩⟩

theorem minus (h : Lin f) (j : Lin g) : Lin (fun x => f x - g x) := by
  intro x y
  dsimp
  rw [h x y,j x y];ring
theorem scale (h : Lin f) (r : ℤ) : Lin (fun x => r * f x) := by
  intro x y
  dsimp
  rw [h x y,mul_add]
end Lin

end Graviterra.Capped.Digits

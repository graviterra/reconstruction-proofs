module
public import TetraStereo.Bits

@[expose] public section
/-!
# Graviterra · Parallel exclusions of imprimitive rays
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
namespace Graviterra.Four.Bits

def scale (k : B) (t : V) : V :=
  ⟨mul k t.a, mul k t.b, mul k t.c, mul k t.d⟩

def distinct (x y : V) :=
  (diff x.a y.a ||| diff x.b y.b) ||| (diff x.c y.c ||| diff x.d y.d)

def weight (t : V) := add (add t.a t.b) (add t.c t.d)

theorem weight_at (t : V) (i : ℕ) : val (weight t) i = wt (point t i) := by
  simp [weight,val_add,wt,point,add_assoc]

theorem distinct_at (x y : V) (i : ℕ) :
    (distinct x y).testBit i = true ↔ point x i ≠ point y i := by
  simp only [distinct,Nat.testBit_or,Bool.or_eq_true,diff_at,decide_eq_true_eq,
    point, ne_eq, Q.mk.injEq]
  tauto

theorem scale_at (k : B) (t : V) (i : ℕ) : point (scale k t) i =
    times (val k i) (point t i) := by
  simp only [point,scale,times,val_mul]

theorem same_at {x y : V} {i : ℕ} (h : (distinct x y).testBit i = false) :
    point x i = point y i := by
  by_contra ne
  have := (distinct_at x y i).mpr ne
  simp [h] at this

def multiple (x y : V) (k : B) : ℕ :=
  rm (nz k.tail &&& nz (weight x)) (distinct x (scale k y))

theorem multiple_at {x y : V} {k : B} {i : ℕ} (h : (multiple x y k).testBit i = true) :
    point x i = times (val k i) (point y i) ∧ 1 < val k i ∧ 0 < wt (point x i) := by
  simp only [multiple,rm_at,Bool.and_eq_true,Nat.testBit_and,nz_at,decide_eq_true_eq,
    weight_at,Bool.not_eq_true'] at h
  obtain ⟨⟨big,pos⟩,e⟩ := h
  refine ⟨(same_at e).trans (scale_at _ _ _),?_,pos⟩
  cases k <;> simp [val] at big ⊢; omega

#print axioms multiple_at
end Graviterra.Four.Bits


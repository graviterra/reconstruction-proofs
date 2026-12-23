module
public import TetraStereo.Gaussian.AbstractReach
import Mathlib.Tactic.Linarith

/-!
# Graviterra · Exact residual rank for arbitrary marks

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The input and output relation is read modulo the reachable subspace.
Subtracting a reachable witness kills the residual exactly. The resulting
formula compares the kernel rank before and after saturation.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {E V : Type} [AddCommGroup E] [AddCommGroup V]

/-- The relation induced by P modulo the common zero relation Z. -/
def test (P : AddSubgroup E) (B A : E →+ V) (Z : AddSubgroup V) (x y : V) :=
  ∃ w ∈ P, x - B w ∈ Z ∧ y - A w ∈ Z

def success (P : AddSubgroup E) (B A : E →+ V) (T : V →+ V) :=
  P ⊓ (A - T.comp B).ker

variable {M : Rank E} {N : Rank V} {P : AddSubgroup E} {Z : AddSubgroup V}
  {B A : E →+ V} {T : V →+ V}

lemma domain (P : AddSubgroup E) (B A : E →+ V) (Z : AddSubgroup V) (x : V) :
    (∃ y, test P B A Z x y) ↔ x ∈ P.map B ⊔ Z := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_,w,hw,h,_⟩
    exact ⟨B w,⟨w,hw,rfl⟩,x-B w,h,add_sub_cancel _ _⟩
  rintro ⟨_,⟨w,hw,rfl⟩,v,hv,rfl⟩
  exact ⟨A w,w,hw,by simpa using hv,by simp⟩

lemma vertical (h : (part P B Z).map A = Z) (y : V) :
    test P B A Z 0 y ↔ y ∈ Z := by
  constructor
  · rintro ⟨w,hw,b,a⟩
    have bz : B w ∈ Z := by simpa using b
    have az : A w ∈ Z := h.le ⟨w,⟨hw,bz⟩,rfl⟩
    simpa using Z.add_mem a az
  intro hy
  exact ⟨0,P.zero_mem,by simp,by simpa using hy⟩

lemma agreement (h : (part P B Z).map (A - T.comp B) = Z)
    (keep : ∀ v ∈ Z, T v ∈ Z) (x : V) :
    test P B A Z x (T x) ↔ x ∈ (success P B A T).map B ⊔ Z := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨w,hw,b,a⟩
    have z : A w - T (B w) ∈ Z := by
      have v := Z.sub_mem (keep _ b) a
      rw [map_sub,sub_sub_sub_cancel_left] at v
      exact v
    obtain ⟨u,hu,t⟩ := h.ge z
    change A u - T (B u) = A w - T (B w) at t
    have m : w-u ∈ success P B A T := by
      refine ⟨P.sub_mem hw hu.1,?_⟩
      change (A - T.comp B) (w-u) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr t.symm
    have r : x - B (w-u) ∈ Z := by
      rw [map_sub,sub_sub_eq_add_sub,add_sub_right_comm]
      exact Z.add_mem b hu.2
    exact ⟨B (w-u),⟨w-u,m,rfl⟩,_,r,add_sub_cancel _ _⟩
  rintro ⟨_,⟨w,hw,rfl⟩,z,hz,rfl⟩
  have t : A w = T (B w) := sub_eq_zero.mp hw.2
  refine ⟨w,hw.1,by simpa using hz,?_⟩
  rw [map_add,t,add_sub_cancel_left]
  exact keep _ hz

def excess (N : Rank V) (P : AddSubgroup E) (B A : E →+ V) (Z : AddSubgroup V)
    (T : V →+ V) :=
  N.r ((success P B A T).map B ⊔ Z) - N.r Z

theorem exact_rank (p : M.good P) (b : Linear M N B) (z : N.good Z)
    (f : Linear M N (A - T.comp B)) (h : (part P B Z).map (A - T.comp B) = Z) :
    M.r (success P B A T) = M.r (part P B Z) - N.r Z + excess N P B A Z T := by
  have k : M.good (success P B A T) := M.meet p f.kernel
  have a := b.restricted k z
  have t := f.nullity (b.part_good p z)
  have u : part (success P B A T) B Z = part P B Z ⊓ (A - T.comp B).ker := by
    unfold success part
    rw [inf_right_comm]
  rw [u] at a
  rw [h] at t
  unfold excess
  linarith only [a,t]

theorem domain_budget (p : M.good P) (b : Linear M N B) (z : N.good Z) :
    N.r (P.map B ⊔ Z) - N.r Z ≤ N.r (P.map B) := by
  have t := N.modular (b.image p) z
  have a := N.mono N.base (N.meet (b.image p) z) bot_le
  linarith only [a,t,N.zero]

/-- The residual identity simultaneously holds for every mark preserving
the reachable chain and its ranked limit. -/
theorem Limit.quotient (l : Limit N (chain P B A) Z)
    (p : M.good P) (b : Linear M N B) (a : Linear M N A) :
    (∀ y, test P B A Z 0 y ↔ y ∈ Z) ∧
    (N.r (P.map B ⊔ Z) - N.r Z = M.r P - M.r (part P B Z)) ∧
    (N.r (P.map B ⊔ Z) - N.r Z ≤ N.r (P.map B)) ∧
    ∀ T : V →+ V, Linear M N (A - T.comp B) →
      (∀ n, ∀ v ∈ chain P B A n, T v ∈ chain P B A n) → (∀ v ∈ Z, T v ∈ Z) →
      (∀ x, test P B A Z x (T x) ↔ x ∈ (success P B A T).map B ⊔ Z) ∧
      M.r (success P B A T) = M.r (part P B Z) - N.r Z + excess N P B A Z T := by
  refine ⟨vertical (l.invariant p b a),b.restricted p l.good,domain_budget p b l.good,?_⟩
  intro T f preserve keep
  have h := l.residual p b a T f preserve keep
  exact ⟨agreement h keep,exact_rank p b l.good f h⟩

#print axioms Limit.quotient
end Graviterra.General.Reach
end

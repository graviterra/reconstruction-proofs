module
public import TetraStereo.TieClean
public import Mathlib.Data.Rat.Cast.Order

/-!
# Graviterra · Rational ties fill the separating hyperplane
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {D : Type} [Fintype D]

lemma rational_ratio (a b : ℝ) (u : ∃ t : ℚ, a = (t:ℝ)) (v : ∃ t : ℚ, b = (t:ℝ))
    (h : 0 < a) (k : b < 0) : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m:ℝ)*a + n*b = 0 := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  let q := -y/x
  have pos : 0 < q := div_pos (neg_pos.mpr (by exact_mod_cast k)) (by exact_mod_cast h)
  have s := Rat.num_pos.mpr pos
  refine ⟨q.num.toNat,q.den,by omega,q.pos,?_⟩
  have e : (q : ℝ) = - (y:ℝ) / (x:ℝ) := by simp [q]
  rw [Rat.cast_def] at e
  have t := (div_eq_div_iff (show (q.den:ℝ) ≠ 0 by exact_mod_cast q.den_ne_zero) h.ne').mp e
  rw [← Int.cast_natCast,Int.toNat_of_nonneg s.le]
  linarith only [t]

lemma dim_equal (A : Bool → D → ℝ) (ha : ∀ i, ∃ p, high A i p)
    (rat : ∀ i j, ∃ t : ℚ, A i j = (t : ℝ)) :
    dim (equalWords A) + 1 = Fintype.card D := by
  classical
  let z := A true - A false
  have e (w) : eval z w = eval (A true) w - eval (A false) w := by
    simp [z,eval,mul_sub,sum_sub_distrib]
  have rz (j) : ∃ t : ℚ, z j = (t:ℝ) := by
    obtain ⟨x,hx⟩ := rat true j
    obtain ⟨y,hy⟩ := rat false j
    exact ⟨x-y,by simp [z,hx,hy]⟩
  obtain ⟨a,pa⟩ : ∃ a, 0 < z a := by
    obtain ⟨w,h⟩ := ha true
    have g := sub_pos.mpr (h false (by decide))
    rw [← e] at g
    by_contra! bad
    exact g.not_ge (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg _) (bad i))
  obtain ⟨b,pb⟩ : ∃ b, z b < 0 := by
    obtain ⟨w,h⟩ := ha false
    have g := sub_neg.mpr (h true (by decide))
    rw [← e] at g
    by_contra! bad
    exact g.not_ge (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (bad i))
  let V := vanish (equalWords A)
  have zmem : z ∈ V := by
    intro w hw
    rw [e]
    exact sub_eq_zero.mpr (Eq.symm hw)
  have zne : z ≠ 0 := fun h => pa.ne' (congrFun h a)
  have first : 0 < finrank ℝ V := by
    by_contra! h
    have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [bot] at zmem
    exact zne zmem
  have axis (x : D → ℝ) (j : D) (m : ℕ) :
      eval x (Pi.single j m) = (m:ℝ) * x j := by
    simp [eval,Pi.single_apply,ite_mul]
  have combine (x : D → ℝ) (i j : D) (m n : ℕ) :
      eval x (Pi.single i m + Pi.single j n) = (m:ℝ)*x i + n*x j := by
    rw [← axis,← axis]
    simp only [eval,Pi.add_apply,Nat.cast_add,add_mul,sum_add_distrib]
  have tie (w) (h : eval z w = 0) : w ∈ equalWords A :=
    (sub_eq_zero.mp ((e w).symm.trans h)).symm
  have small (x : D → ℝ) (hx : x ∈ V) (zero : x a = 0) : x = 0 := by
    have prop (i j) (pi : 0 < z i) (pj : z j < 0) : x i = 0 ↔ x j = 0 := by
      obtain ⟨m,n,pm,pn,eq⟩ := rational_ratio _ _ (rz i) (rz j) pi pj
      have g := hx _ (tie _ ((combine z i j m n).trans eq))
      rw [combine] at g
      constructor
      · intro u
        rw [u,mul_zero,zero_add] at g
        exact (mul_eq_zero.mp g).resolve_left (by exact_mod_cast pn.ne')
      intro u
      rw [u,mul_zero,add_zero] at g
      exact (mul_eq_zero.mp g).resolve_left (by exact_mod_cast pm.ne')
    funext j
    rcases lt_trichotomy (z j) 0 with l|u|l
    · exact (prop a j pa l).mp zero
    · have g := hx _ (tie _ ((axis z j 1).trans (by rw [u,mul_zero])))
      rw [axis,Nat.cast_one,one_mul] at g
      exact g
    exact (prop j b l pb).mpr ((prop a b pa pb).mp zero)
  let f : V →ₗ[ℝ] ℝ := (LinearMap.proj a).comp V.subtype
  have inj : Function.Injective f := by
    intro x y h
    exact sub_eq_zero.mp (Subtype.ext (small _ (x-y).property (sub_eq_zero.mpr h)))
  have upper := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_self] at upper
  have n := dimension (equalWords A)
  change dim (equalWords A) + finrank ℝ V = _ at n
  omega

theorem rational_count [Nontrivial D] (A : Bool → D → ℝ) (ha : ∀ i, ∃ p, high A i p)
    (rat : ∀ i j, ∃ t : ℚ, A i j = (t : ℝ)) (hd : 4 ≤ Fintype.card D) :
    IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A (pairMax A) E ∧ E.card = n}
      (Fintype.card D + 3) := by
  have n := dim_equal A ha rat
  have h := cleanDet (pair_law A) (pair_count A ha)
  have eq : min (2 * Fintype.card D) (2 * Fintype.card D - dim (equalWords A) + 2) =
      Fintype.card D + 3 := by omega
  rwa [eq] at h

#print axioms rational_count
end Graviterra.Ties
end

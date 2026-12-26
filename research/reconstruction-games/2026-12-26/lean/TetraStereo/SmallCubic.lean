module
public import TetraStereo.GameUniform
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section
/-! Graviterra · The cubic target and its degree in SMALL §6. -/
open Polynomial
open scoped Classical
namespace Graviterra.Absorption.Small.Cubic

def p : ℚ[X] := C 1*X^3 + C (-8)*X^2 + C 12*X + C (-4)

theorem deg : p.natDegree = 3 := natDegree_cubic one_ne_zero
theorem mon : p.Monic := leadingCoeff_cubic one_ne_zero

theorem no_rat (x : ℚ) : ¬IsRoot p x := by
  intro h
  have eq : x^3-8*x^2+12*x-4=0 := by
    simp [IsRoot,p] at h
    linarith
  have nz : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  rw [← x.num_div_den] at eq
  field_simp at eq
  have e : x.num^3 - 8*x.num^2*x.den + 12*x.num*(x.den:ℤ)^2 - 4*(x.den:ℤ)^3 = 0 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linarith
  have mod := congrArg (fun z : ℤ => (z : ZMod 3)) e
  push_cast at mod
  have test : ∀ a b : ZMod 3, a^3-8*a^2*b+12*a*b^2-4*b^3=0 → a=0 ∧ b=0 := by decide
  obtain ⟨a,b⟩ := test _ _ mod
  have da : (3:ℕ) ∣ x.num.natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp a)
  have db : (3:ℕ) ∣ x.den := (ZMod.natCast_eq_zero_iff _ _).mp b
  have d := Nat.dvd_gcd da db
  rw [x.reduced.gcd_eq_one] at d
  exact (by decide : ¬ (3:ℕ) ∣ 1) d

theorem irreducible : Irreducible p := by
  have ne : p ≠ 1 := fun e => by have h := deg;rw [e,natDegree_one] at h;omega
  rw [mon.irreducible_iff_lt_natDegree_lt ne]
  intro q hq hd
  rw [deg,Finset.mem_Ioc] at hd
  rw [hq.eq_X_add_C (show q.natDegree = 1 by omega),←sub_neg_eq_add,← C_neg,dvd_iff_isRoot]
  exact no_rat _

theorem target : ∃ α : ℝ, 1 < α ∧ α < 2 ∧ α^3-8*α^2+12*α-4=0 ∧
    minpoly ℚ α = p ∧ (minpoly ℚ α).natDegree = 3 := by
  let f := fun t : ℝ => t^3-8*t^2+12*t-4
  have c : Continuous f := by unfold f;fun_prop
  obtain ⟨α,⟨lo,hi⟩,e⟩ := intermediate_value_Ioo' (show (1:ℝ) ≤ 2 by norm_num)
    c.continuousOn (show 0 ∈ Set.Ioo (f 2) (f 1) by norm_num [f])
  have z : aeval α p = 0 := by
    unfold f at e
    simp [p]
    linarith
  have m := (minpoly.eq_of_irreducible_of_monic irreducible z mon).symm
  exact ⟨α,lo,hi,e,m,m ▸ deg⟩

end Graviterra.Absorption.Small.Cubic

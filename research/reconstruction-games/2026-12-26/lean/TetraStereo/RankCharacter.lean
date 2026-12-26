module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
/-!
# Graviterra · Nonvanishing of each nontrivial cyclic mode

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

We give the degree argument of Mathlib's
`IsPrimitiveRoot.sum_eq_zero_iff_forall_eq` over the coefficient field,
assuming irreducibility of the prime cyclotomic there.
-/

noncomputable section
namespace Graviterra.Rank
open Finset Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def chi (t : ZMod p) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) ^ t.val

theorem chi_zero : chi (0 : ZMod p) = 1 := by simp [chi]

theorem chi_add (x y : ZMod p) : chi (x + y) = chi x * chi y := by
  have h := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  simp only [chi,ZMod.val_add,← pow_add]
  simpa only [← h.eq_orderOf] using
    pow_mod_orderOf (Complex.exp (2 * Real.pi * Complex.I / p)) (x.val + y.val)

theorem chi_inj : Function.Injective (chi (p := p)) := fun x y h =>
  ZMod.val_injective p ((Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_inj
      x.val_lt y.val_lt h)

theorem chi_mul (x y : ZMod p) : chi (x * y) = chi x ^ y.val := by
  have h := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  simp only [chi,ZMod.val_mul,← pow_mul]
  simpa only [← h.eq_orderOf] using
    pow_mod_orderOf (Complex.exp (2 * Real.pi * Complex.I / p)) (x.val * y.val)

theorem chi_prim (x : ZMod p) (hx : x ≠ 0) : IsPrimitiveRoot (chi x) p := by
  apply (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_of_coprime x.val
  exact (hp.out.coprime_iff_not_dvd.mpr (fun h =>
    hx (by rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff];exact h))).symm

private def residues : Fin p ≃ ZMod p where
  toFun i := i.val
  invFun j := ⟨j.val,j.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv j := ZMod.natCast_zmod_val j

private theorem constant_coeff (K : IntermediateField ℚ ℝ)
    (hirr : Irreducible (cyclotomic p K)) (z : ℂ) (hz : IsPrimitiveRoot z p)
    (u : Fin p → K) (hu : ∑ j, ((u j : ℝ) : ℂ) * z ^ j.val = 0) :
    ∀ a b, u a = u b := by
  let : Algebra K ℂ := (Complex.ofRealHom.comp K.val.toRingHom).toAlgebra
  let P : K[X] := ∑ i, C (u i) * X ^ i.val
  have hP (i : Fin p) : u i = P.coeff i := by simp [P, ← Fin.ext_iff]
  have hdeg : P.degree ≤ ↑(p - 1) :=
    (degree_sum_le ..).trans (Finset.sup_le fun _ _ ↦ by grw [degree_C_mul_X_pow_le]; simp; grind)
  have hzero : aeval z P = 0 := by
    simp only [P,map_sum,map_mul,aeval_C,map_pow,aeval_X]
    exact hu
  rw [← minpoly.dvd_iff, ← hz.minpoly_eq_cyclotomic_of_irreducible hirr] at hzero
  obtain ⟨c,hc⟩ := hzero
  rw [hc, degree_mul, degree_cyclotomic, Nat.totient_prime hp.out] at hdeg
  have h : c.degree ≤ 0 := (WithBot.add_le_add_iff_left (x := ↑(p - 1)) (by simp)).mp (by simpa)
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (natDegree_eq_zero_iff_degree_le_zero.mpr h)
  simp [hP, hc, cyclotomic_prime]

def mode (x : ZMod p) (f : ZMod p → ℝ) : ℂ := ∑ a, (f a : ℂ) * chi (x * a)

theorem mode_ne_zero (K : IntermediateField ℚ ℝ)
    (hirr : Irreducible (cyclotomic p K)) (x : ZMod p) (hx : x ≠ 0)
    (f : ZMod p → ℝ) (hm : ∀ a, f a ∈ K) (hne : ∃ a b, f a ≠ f b) :
    mode x f ≠ 0 := by
  intro h
  let u : Fin p → K := fun i => ⟨f (residues i),hm _⟩
  have hc : ∑ i, ((u i : ℝ) : ℂ) * chi x ^ i.val = 0 := by
    refine Eq.trans ?_ h
    refine Fintype.sum_equiv residues _ _ fun i => ?_
    rw [chi_mul,show (residues i : ZMod p).val = i.val from ZMod.val_natCast_of_lt i.isLt]
  obtain ⟨a,b,hne⟩ := hne
  obtain ⟨i,rfl⟩ := residues.surjective a
  obtain ⟨j,rfl⟩ := residues.surjective b
  exact hne (congrArg Subtype.val (constant_coeff K hirr _ (chi_prim x hx) u hc i j))

end Graviterra.Rank

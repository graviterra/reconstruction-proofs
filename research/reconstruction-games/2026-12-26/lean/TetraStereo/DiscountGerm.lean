module
public import TetraStereo.DiscountDegree
public import Mathlib.Order.Filter.FilterProduct
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology Polynomial
open scoped Classical IntermediateField
/-! Graviterra · Rational absorbing games with arbitrary stage rewards. -/
namespace Graviterra.Discount
open Graviterra.Absorption
variable {I J : Type} [Fintype I] [Fintype J]


abbrev H := Germ (hyperfilter ℕ : Filter ℕ) ℝ
abbrev emb : (ℕ → ℝ) →+* H := Germ.coeRingHom _
def Near (x : H) (a : ℝ) := x.Tendsto (𝓝 a)
variable {a b : ℝ} {x y : H}

theorem Near.add (hx : Near x a) (hy : Near y b) : Near (x+y) (a+b) := by
  induction x using Germ.inductionOn with | _ u =>
  induction y using Germ.inductionOn with | _ v =>
  exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp hx).add (Germ.coe_tendsto.mp hy))
theorem Near.mul (hx : Near x a) (hy : Near y b) : Near (x*y) (a*b) := by
  induction x using Germ.inductionOn with | _ u =>
  induction y using Germ.inductionOn with | _ v =>
  exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp hx).mul (Germ.coe_tendsto.mp hy))
theorem Near.div (hx : Near x a) (hy : Near y b) (hb : b ≠ 0) : Near (x/y) (a/b) := by
  induction x using Germ.inductionOn with | _ u =>
  induction y using Germ.inductionOn with | _ v =>
  exact Germ.coe_tendsto.mpr ((Germ.coe_tendsto.mp hx).div (Germ.coe_tendsto.mp hy) hb)
theorem Near.unique (hx : Near x a) (hy : Near x b) : a = b := by
  induction x using Germ.inductionOn with | _ u =>
  exact tendsto_nhds_unique (Germ.coe_tendsto.mp hx) (Germ.coe_tendsto.mp hy)
theorem near_const (a : ℝ) : Near (emb fun _ => a) a :=
  Germ.coe_tendsto.mpr tendsto_const_nhds
theorem near_rat (q : ℚ) : Near q q := by
  let f := emb.comp (Pi.constRingHom ℕ ℝ)
  rw [← map_ratCast f]
  exact near_const _
theorem near_zero : Near 0 0 := near_const _
theorem near_one : Near 1 1 := near_const _

theorem Near.pow (hx : Near x a) (n : ℕ) : Near (x^n) (a^n) := by
  induction n with
  | zero => simpa using near_one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul hx

theorem Near.eval (hx : Near x 0) (p : ℚ[X]) : Near (aeval x p) (p.coeff 0) := by
  induction p using Polynomial.recOnHorner with
  | M0 => simpa using near_zero
  | MC p r _ _ ih => simpa using ih.add (near_rat r)
  | MX p _ ih => simpa using ih.mul hx

theorem factor (hx : Near x 0) (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ u : H, ∃ q : ℚ, q ≠ 0 ∧ Near u q ∧ aeval x p = x^n * u := by
  induction p using Polynomial.recOnHorner with
  | M0 => contradiction
  | MC p r h0 hr _ =>
    refine ⟨0,_,r,hr,?_,by rw [pow_zero,one_mul]⟩
    simpa [h0] using hx.eval (p+C r)
  | MX p h ih =>
    obtain ⟨n,u,q,hn,hu,e⟩ := ih h
    exact ⟨n+1,u,q,hn,hu, by rw [map_mul,aeval_X,e,pow_succ];ring⟩
end Graviterra.Discount

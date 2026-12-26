module
public import TetraStereo.PrecisionNormalize
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

open Graviterra.Absorption Graviterra.Laws

theorem data_scale {T : ℝ → Mat n ℝ} {F G : ℝ → Vec n ℝ}
    (hT : reg T) (hF : ∀ i, MeromorphicAt (fun a => F a i) 0)
    (hG : ∀ i, MeromorphicAt (fun a => G a i) 0)
    (c : Vec n ℚ) (x y : Vec n ℝ) :
    ∃ K : ℕ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ B : Scale (n+1),
      B.w 76 = (a⁻¹)^K ∧ (B.w 0)⁻¹^2 ≤ a^2 ∧ Grid B 0 (companion c) ∧
      ((obs (T a)).det ≠ 0 → 1 ≤ B.w 0*|(obs (T a)).det|) ∧
      (∀ i, |x i| ≤ B.w 0) ∧ (∀ i, |y i| ≤ B.w 0) ∧
      AuxSize (B.w 0) (mask n ℝ*T a + adjust (F a) (G a) (a^(n+1)),F a,G a,a^(n+1)) ∧
      1 ≤ B.w 0 * |a^(n+1)| := by
  obtain ⟨d,hd,hden⟩ := fixed_grid (companion c)
  have hM : reg (fun a => mask n ℝ*T a + adjust (F a) (G a) (a^(n+1))) := by
    intro i j
    simp only [Matrix.add_apply,adjust,Matrix.of_apply]
    apply MeromorphicAt.fun_add ((reg.fixed _).mul hT i j)
    exact ((MeromorphicAt.fun_mul (by fun_prop) (hF i))).mul (hG j)
  have hx := sized (f:=fun _ => x) (fun _ => by fun_prop)
  have hy := sized (f:=fun _ => y) (fun _ => by fun_prop)
  have hg := size_matrix (reg.fixed (cast (companion c)))
  have hs := limited (f:=fun a : ℝ => a^(n+1)) (by fun_prop)
  obtain ⟨p,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ :=
    ((eventually_ge_atTop n).and ((limited_obs hT).and (hx.and (hy.and (hg.and
      ((sized hF).and ((sized hG).and ((size_matrix hM).and (hs.and
        (limited (f:=fun _ => (d:ℝ)) (by fun_prop))))))))))).exists
  refine ⟨(p+1)*(8*(n+1+1))^76,?_⟩
  filter_upwards [ready (n+1),self_mem_nhdsWithin,h2,h3,h4,h5,h6,h7,h8,h9,h10]
    with a hr ha ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10
  change 0 < a at ha
  refine ⟨scale (n+1) p a hr.1 hr.2,rfl,sufficient hr.1 hr.2 ha,?_⟩
  simp only [scale,pow_zero,mul_one]
  refine ⟨⟨by simpa [cast] using ha5,d,hd,by simpa using ha10,hden⟩,ha2,ha3,ha4,⟨ha8,ha6,ha7,ha9⟩,?_⟩
  rw [abs_of_pos (by positivity)]
  have low : 1 ≤ a⁻¹ := by linarith [hr.1]
  have he : (a⁻¹)^(n+1) * a^(n+1) = 1 := by rw [←mul_pow,inv_mul_cancel₀ ha.ne',one_pow]
  exact he.ge.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ low (Nat.succ_le_succ h1)) (by positivity))

end Graviterra.Construction.Precision

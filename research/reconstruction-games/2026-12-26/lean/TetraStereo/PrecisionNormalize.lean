module
public import TetraStereo.PrecisionAll
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}


theorem normalization {I : Type} [Fintype I] {x : I → ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ y : I → ℝ, (∀ i, |x i - y i| ≤ a^2) →
    ∀ i, 0 < y i ∧ |y i/(∑ j, y j) - x i| < a := by
  let c : ℝ := Fintype.card I
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have h1 : ∀ᶠ a in 𝓝[>] (0:ℝ), 2*(c+1)*a < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simp) |>.filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, a < x i := eventually_all.mpr fun i =>
    (gt_mem_nhds (hx i)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1,h2,self_mem_nhdsWithin] with a hav hb hp
  change 0 < a at hp
  have ha : a^2 ≤ a := by nlinarith [mul_nonneg hc hp.le]
  intro y hy i
  have lt : c*a^2 + a^2 < a/2 := by linarith [mul_lt_mul_of_pos_right hav hp]
  have ss : |1 - ∑ j, y j| ≤ c*a^2 := by
    rw [←hs,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [c] using sum_le_sum (s:=univ) (fun j _ => hy j)
  have sy : 1/2 < ∑ j, y j := by
    nlinarith [le_abs_self (1 - ∑ j, y j),mul_nonneg hc hp.le]
  have hi : x i ≤ 1 := hs ▸ single_le_sum (f:=x) (fun j _ => (hx j).le) (mem_univ i)
  refine ⟨by linarith [le_abs_self (x i-y i),hy i,hb i],?_⟩
  have pos : 0 < ∑ j, y j := by linarith
  rw [div_sub' pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  calc
    _ = |y i - x i + x i*(1-∑ j, y j)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ a^2 + 1*(c*a^2) := by
      rw [abs_mul,abs_of_pos (hx i),abs_sub_comm (y i)]
      exact add_le_add (hy i) (mul_le_mul hi ss (abs_nonneg _) zero_le_one)
    _ < _ := by nlinarith

theorem sufficient {a : ℝ} {m p : ℕ} (ha : 2 ≤ a⁻¹) (hm : (m:ℝ) ≤ a⁻¹)
    (hp : 0 < a) : ((scale m p a ha hm).w 0)⁻¹ ^ 2 ≤ a^2 := by
  apply pow_le_pow_left₀ (inv_nonneg.mpr ((scale m p a ha hm).pos _).le)
  rw [inv_le_comm₀ ((scale m p a ha hm).pos _) hp]
  simp only [scale,pow_zero,mul_one]
  exact le_self_pow₀ (by linarith) (by omega)

theorem fixed_grid (A : Mat n ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, Den d (A i j) := by
  let d := ∏ i, ∏ j, (A i j).den
  refine ⟨d,prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _,fun i j => ?_⟩
  have h : (A i j).den ∣ d := dvd_trans (dvd_prod_of_mem (fun j => (A i j).den)
    (mem_univ j)) (dvd_prod_of_mem _ (mem_univ i))
  exact Den.lift ⟨(A i j).num,by rw [mul_comm,Rat.mul_den_eq_num]⟩ h

theorem size_matrix {T : ℝ → Mat n ℝ} (h : reg T) :
    ∀ᶠ p : ℕ in atTop, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i j, |T a i j| ≤ (a⁻¹)^(p+1) := by
  simp only [eventually_all]
  exact fun i j => limited (h i j)

end Graviterra.Construction.Precision

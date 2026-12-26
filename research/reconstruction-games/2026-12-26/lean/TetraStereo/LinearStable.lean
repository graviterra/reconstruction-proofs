module
public import TetraStereo.LinearRecur
public import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Filter Topology
variable {d k : ℕ} {x : Word d} {g : Gaps d k}


theorem act_lim {P : ℕ → RealWord d} {f z : RealWord d} {q : ℕ → RealWord d}
    (h : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (f i)))
    (hz : Tendsto q atTop (𝓝 z)) :
    Tendsto (fun n => act (P n) (q n)) atTop (𝓝 (act f z)) :=
  tendsto_finsetSum _ fun i _ => (h i).mul (tendsto_pi_nhds.mp hz i)

theorem preserve_sign {v : ℝ} {m : ℕ → ℕ} {u : ℕ → ℤ}
    (hm : Tendsto m atTop atTop)
    (he : Tendsto (fun n => (u n:ℝ) - (m n:ℝ)*v) atTop (𝓝 0)) (hv : 0 ≤ v) :
    ∀ᶠ n in atTop, 0 ≤ u n ∧ (v=0 → u n=0) := by
  rcases hv.eq_or_lt with e|e
  · filter_upwards [vanish (z:=u) (by simpa [←e] using he)] with n hn
    exact ⟨hn.ge,fun _ => hn⟩
  filter_upwards [(escape hm he e).eventually (eventually_ge_atTop 0)] with n hn
  exact ⟨by exact_mod_cast hn,fun t => (e.ne' t).elim⟩

theorem stable {F : RealGaps d k} (h : RealCertificate g F x)
    {f : ℕ → Gaps d k} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (he : ∀ a i, Tendsto (fun n => (f n a i:ℝ) - (m n:ℝ)*F a i) atTop (𝓝 0))
    (eq : ∀ n a, act (F a) (liftW x) = 0 → score (f n a) x = 0) :
    ∃ n, ∀ z : Word d, z none = 0 → (∀ i, x i = 0 → 0 ≤ z i) → z ≠ 0 →
      ∃ a, score (f n a) x = 0 ∧ score (f n a) z < 0 := by
  by_contra! bad
  choose z ha hz hn hs using bad
  let s (n : ℕ) := ‖liftW (z n)‖⁻¹
  let w n := s n • liftW (z n)
  have nz (n) : liftW (z n) ≠ 0 := by
    intro e
    apply hn n
    ext i
    have hi : (z n i:ℝ) = 0 := congrFun e i
    exact_mod_cast hi
  have sp (n) : 0 < s n := inv_pos.mpr (norm_pos_iff.mpr (nz n))
  have mem (n) : w n ∈ Metric.sphere (0:RealWord d) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos (sp n),s]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz n))
  obtain ⟨v,hv,φ,hφ,lim⟩ := (isCompact_sphere _ _).tendsto_subseq mem
  have vn : v ≠ 0 := by intro e;simp [e] at hv
  have vc : cone x v := by
    constructor
    · have t := tendsto_pi_nhds.mp lim none
      exact tendsto_nhds_unique t (by simp [w,liftW,ha])
    · intro i hi
      apply ge_of_tendsto (tendsto_pi_nhds.mp lim i)
      exact Eventually.of_forall fun n => mul_nonneg (sp _).le (by exact_mod_cast hz (φ n) i hi :
        (0:ℝ) ≤ z (φ n) i)
  obtain ⟨a,aa,neg⟩ := h.active v vc vn
  let P (n : ℕ) (i : Idx d) : ℝ := (f n a i:ℝ) - (m n:ℝ)*F a i
  have lt := act_lim (P:=P ∘ φ) (f:=0) (fun i => (he a i).comp hφ.tendsto_atTop) lim
  have lt' := act_lim (P:=fun _ => F a) (f:=F a) (fun _ => tendsto_const_nhds) lim
  have t := lt.add lt'
  simp only [show act 0 v = 0 by simp [act],zero_add] at t
  obtain ⟨j,hj,hj',mj⟩ := ((t.eventually (gt_mem_nhds neg)).and
    ((lt'.eventually (gt_mem_nhds neg)).and
      ((hm.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)))).exists
  let n := φ j
  change act (P n) (w n) + act (F a) (w n) < 0 at hj
  change act (F a) (w n) < 0 at hj'
  have eq' : act (P n) (w n) =
      (score (f n a) (z n):ℝ)*s n - (m n:ℝ)*act (F a) (w n) := by
    simp only [P,score,act,Int.cast_sum,Int.cast_mul,w,Pi.smul_apply,smul_eq_mul,liftW,
      sub_mul,sum_sub_distrib,sum_mul,mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  rw [eq'] at hj
  have hn' : (1:ℝ) ≤ m n := by exact_mod_cast (show 1 ≤ m n from mj)
  have nn : (0:ℝ) ≤ score (f n a) (z n) := by exact_mod_cast hs n a (eq n a aa)
  nlinarith [mul_nonneg nn (sp n).le]

end Graviterra.Isolation

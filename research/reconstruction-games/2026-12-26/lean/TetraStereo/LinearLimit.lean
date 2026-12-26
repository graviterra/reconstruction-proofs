module
public import TetraStereo.LinearSequence
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Filter Topology
variable {d k : ℕ} {x : Word d} {g : Gaps d k}

namespace Along
variable {F : RealGaps d k} {U : ℕ → Gaps d k} {m : ℕ → ℤ}

theorem margin (h : Along g x U m F) (hx : ∀ i, 0 ≤ x i) (hx₀ : 0 < x none)
    (n a) : 1 ≤ score (U n a) x := by
  have sz : 0 < size x := sum_pos' (fun i _ => hx _) ⟨none,mem_univ _,hx₀⟩
  have fit := le_mul_of_one_le_left (show 0 ≤ size x+1 by omega) (show 1 ≤ m n from h.pos n)
  exact (h.test _ x ⟨hx,sz,by omega⟩).mpr (fun i => mul_comm _ _) a

theorem evaluate (h : Along g x U m F) (z : Word d) (a) :
    Tendsto (fun n => (score (U n a) z:ℝ) / (m n:ℝ)) atTop (𝓝 (act (F a) (liftW z))) := by
  have ht := tendsto_finsetSum univ fun i _ => (h.conv a i).mul_const (z i:ℝ)
  simpa only [score,act,liftW,Int.cast_sum,Int.cast_mul,sum_div,div_mul_eq_mul_div] using ht

theorem feasible (h : Along g x U m F) (hx : ∀ i, 0 ≤ x i) (hx₀ : 0 < x none)
    (a) : 0 ≤ act (F a) (liftW x) := by
  apply ge_of_tendsto (h.evaluate x a)
  exact Eventually.of_forall fun n => div_nonneg
    (by exact_mod_cast (show 0 ≤ score (U n a) x from le_trans zero_le_one (h.margin hx hx₀ n a)))
    (by exact_mod_cast (h.pos n).le)

theorem drift (h : Along g x U m F) {a} (ha : 0 < act (F a) (liftW x)) :
    Tendsto (fun n => (score (U n a) x:ℝ)) atTop atTop := by
  have hm : Tendsto (fun j => (m j:ℝ)) atTop atTop := tendsto_intCast_atTop_atTop.comp h.high
  have hv := h.evaluate x a
  refine tendsto_atTop_mono' _ ?_ (hm.atTop_mul_const (half_pos ha))
  filter_upwards [hv.eventually (lt_mem_nhds (show act (F a) (liftW x)/2 < act (F a) (liftW x)
    from half_lt_self ha))] with n hn
  rw [mul_comm]
  exact ((lt_div_iff₀ (by exact_mod_cast h.pos n : (0:ℝ)<m n)).mp hn).le

theorem active (h : Along g x U m F) (hx : ∀ i, 0 ≤ x i) (hx₀ : 0 < x none)
    (z : Word d) (ha : z none = 0) (hz : ∀ i, x i = 0 → 0 ≤ z i) (hn : z ≠ 0) :
    ∃ a, act (F a) (liftW x) = 0 ∧ act (F a) (liftW z) ≤ -1 := by
  by_contra! fail
  let w (n : ℕ) (i : Idx d) := m n*x i+z i
  have nonneg : ∀ᶠ n in atTop, ∀ i, 0 ≤ w n i := by
    apply eventually_all.mpr
    intro i
    rcases (hx i).eq_or_lt with e|e
    · exact Eventually.of_forall fun n => by simp [w,←e,hz i e.symm]
    filter_upwards [h.high.eventually (eventually_ge_atTop (-z i))] with n hn'
    have := le_mul_of_one_le_right (h.pos n).le (show 1 ≤ x i from e)
    unfold w
    omega
  have winall : ∀ᶠ n in atTop, ∀ a, 0 < score (U n a) (w n) := by
    apply eventually_all.mpr
    intro a
    have aux : ∀ᶠ n in atTop, (0:ℝ) < (score (U n a) x:ℝ) + score (U n a) z / (m n:ℝ) := by
      rcases (h.feasible hx hx₀ a).eq_or_lt with e|e
      · filter_upwards [(h.evaluate z a).eventually (lt_mem_nhds (fail a e.symm))] with n hn'
        have u : (1:ℝ) ≤ score (U n a) x := by exact_mod_cast h.margin hx hx₀ n a
        linarith
      exact ((h.drift e).atTop_add (h.evaluate z a)).eventually (eventually_gt_atTop _)
    filter_upwards [aux] with n hn'
    have pos : (0:ℝ) < m n := by exact_mod_cast h.pos n
    have he := mul_pos hn' pos
    rw [add_mul,div_mul_cancel₀ _ pos.ne'] at he
    have t : 0 < score (U n a) x * m n + score (U n a) z := by exact_mod_cast he
    simp only [score,w,mul_add,sum_add_distrib,sum_mul] at t ⊢
    convert t using 2
    congr 1
    funext i
    ring
  obtain ⟨n,h1,h2,h3⟩ :=
    (nonneg.and (winall.and (h.high.eventually (eventually_ge_atTop (size z))))).exists
  have hw : valid (m n * (size x+1)) (w n) := by
    refine ⟨h1,sum_pos' (fun i _ => h1 _) ⟨none,mem_univ _,?_⟩,?_⟩
    · simpa [w,ha] using mul_pos (h.pos n) hx₀
    · simp only [size,w,sum_add_distrib,← mul_sum,mul_add,mul_one]
      exact add_le_add le_rfl h3
  have hr := (h.test n _ hw).mp h2
  apply hn
  funext i
  cases i with
  | none => exact ha
  | some i =>
    have hi := hr i
    simp only [w,ha,add_zero] at hi
    exact (mul_eq_zero.mp (show z (some i)*x none = 0 by linarith)).resolve_right hx₀.ne'

theorem certificate (h : Along g x U m F) (hx : ∀ i, 0 ≤ x i) (hx₀ : 0 < x none)
    (strict : ∀ i, Function.Injective (ext g i)) :
    RealCertificate g F x := by
  refine ⟨hx,hx₀,?_,?_,h.feasible hx hx₀,real_test (h.active hx hx₀)⟩
  · intro a
    by_contra! hh
    have sub : score (U 0 a) x ≤ 0 := by
      apply sum_nonpos
      intro i _
      rcases (hx i).eq_or_lt with eq|lt
      · simp [← eq]
      have ne : g a i ≠ 0 := fun e => by
        have := strict i (a₁:=some a) (a₂:=none) e
        contradiction
      have hi : U 0 a i < 0 := h.order 0 i (some a) none (lt_of_le_of_ne (hh i lt) ne)
      exact mul_nonpos_of_nonpos_of_nonneg hi.le lt.le
    linarith [h.margin hx hx₀ 0 a]
  · intro i a b he
    have cv (c) : Tendsto (fun n => (ext (U n) i c:ℝ) / (m n:ℝ)) atTop (𝓝 (extR F i c)) := by
      cases c
      · simp [ext,extR]
      · exact h.conv _ _
    apply le_of_tendsto_of_tendsto (cv a) (cv b)
    exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
      (by exact_mod_cast (h.order n i a b he).le) (by exact_mod_cast (h.pos n).le)
end Along

/-- TWO, Theorem B, including unused probes. A bounded cost ratio along
an unbounded subsequence already gives a linear construction at all budgets. -/
theorem linear_criterion (hx : ∀ i, 0 ≤ x i) (hx₀ : 0 < x none)
    (strict : ∀ i, Function.Injective (ext g i)) :
    (OftenLinear g x ↔ ∃ F, RealCertificate g F x) ∧
    (LinearPrice g x ↔ ∃ F, RealCertificate g F x) ∧
    (LinearPrice g x ↔ ∃ f, WeakCertificate g f x) := by
  have nec : OftenLinear g x → ∃ F, RealCertificate g F x := by
    intro h
    obtain ⟨U,m,F,along⟩ := subsequence h hx
    exact ⟨_,along.certificate hx hx₀ strict⟩
  exact ⟨⟨nec,fun ⟨_,h⟩ => h.linear.often⟩,
    ⟨fun h => nec h.often,fun ⟨_,h⟩ => h.linear⟩,
    ⟨fun h => (nec h.often).elim fun _ e => e.integral,fun ⟨_,h⟩ => h.linear⟩⟩
end Graviterra.Isolation

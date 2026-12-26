module
public import TetraStereo.IsolationBalance
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Filter Topology
variable {d k : ℕ} {x : Word d} {g : Gaps d k}


theorem recurrent {I : Type} [Fintype I] (v : I → ℝ) :
    ∃ (m : ℕ → ℕ) (z : ℕ → I → ℤ),
      Tendsto m atTop atTop ∧
      ∀ i, Tendsto (fun n => (z n i:ℝ) - (m n:ℝ)*v i) atTop (𝓝 0) := by
  let f (n : ℕ) (i : I) := Int.fract ((n:ℝ)*v i)
  have h (n) : f n ∈ Set.Icc (0:I → ℝ) 1 :=
    ⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩
  obtain ⟨u,_,φ,hφ,hu⟩ := isCompact_Icc.tendsto_subseq h
  let m (n : ℕ) := φ (n+n) - φ n
  let z (n : ℕ) (i : I) := ⌊(φ (n+n):ℝ)*v i⌋ - ⌊(φ n:ℝ)*v i⌋
  have hn (n : ℕ) : n ≤ m n := by
    have ht (l : ℕ) : φ n + l ≤ φ (n+l) := by
      induction l with
      | zero => simp
      | succ l ih => exact Nat.succ_le_of_lt (ih.trans_lt (hφ (Nat.lt_succ_self _)))
    unfold m
    have := ht n
    omega
  refine ⟨m,z,tendsto_atTop_mono hn tendsto_id,?_⟩
  intro i
  have e := tendsto_pi_nhds.mp hu i
  have tt : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  have h0 := e.sub (e.comp tt)
  rw [sub_self] at h0
  refine h0.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,z,f,Int.fract,m,Int.cast_sub,
    Nat.cast_sub (hφ.monotone (Nat.le_add_right n n))]
  ring

abbrev RealWord (d : ℕ) := Idx d → ℝ
abbrev RealGaps (d k : ℕ) := Idx k → RealWord d
def act (v z : RealWord d) := ∑ i, v i * z i
def liftW (x : Word d) : RealWord d := fun i => x i
def cone (x : Word d) (z : RealWord d) := z none = 0 ∧ ∀ i, x i = 0 → 0 ≤ z i
def extR (F : RealGaps d k) (i : Idx d) (a : Option (Idx k)) := a.elim 0 (fun j => F j i)

structure RealCertificate (g : Gaps d k) (F : RealGaps d k) (x : Word d) : Prop where
  nonneg (i) : 0 ≤ x i
  anchor : 0 < x none
  favorable (a) : ∃ i, 0 < x i ∧ 0 < g a i
  monotone (i a b) : ext g i a < ext g i b → extR F i a ≤ extR F i b
  feasible (a) : 0 ≤ act (F a) (liftW x)
  active (z : RealWord d) : cone x z → z ≠ 0 →
    ∃ a, act (F a) (liftW x) = 0 ∧ act (F a) z < 0

theorem escape {m : ℕ → ℕ} {z : ℕ → ℤ} {v : ℝ}
    (hm : Tendsto m atTop atTop)
    (h : Tendsto (fun n => (z n:ℝ) - (m n:ℝ)*v) atTop (𝓝 0))
    (hv : 0 < v) : Tendsto (fun n => (z n:ℝ)) atTop atTop := by
  have ht : Tendsto (fun n => (m n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  simpa only [sub_add_cancel] using h.add_atTop (ht.atTop_mul_const hv)

theorem vanish {z : ℕ → ℤ} (h : Tendsto (fun n => (z n:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, z n = 0 := by
  filter_upwards [h.eventually (Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) zero_lt_one)] with n hn
  have e : -1 < z n ∧ z n < 1 := by exact_mod_cast (show -(1:ℝ) < z n ∧ (z n:ℝ) < 1 from hn)
  omega

theorem real_test {F : RealGaps d k}
    (h : ∀ u : Word d, u none = 0 → (∀ i, x i = 0 → 0 ≤ u i) → u ≠ 0 →
      ∃ a, act (F a) (liftW x) = 0 ∧ act (F a) (liftW u) ≤ -1)
    (v : RealWord d) (hc : cone x v) (hne : v ≠ 0) :
    ∃ a, act (F a) (liftW x) = 0 ∧ act (F a) v < 0 := by
  by_contra! fail
  obtain ⟨m,z,hm,hz⟩ := recurrent v
  have zero (i) (hi : v i = 0) : ∀ᶠ n in atTop, z n i = 0 :=
    vanish (by simpa [hi] using hz i)
  have good : ∀ᶠ n in atTop, ∀ i, x i = 0 → 0 ≤ z n i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : x i = 0
    · rcases (hc.2 i hi).eq_or_lt with e|e
      · exact (zero i e.symm).mono fun n hn _ => hn.ge
      exact ((escape hm (hz i) e).eventually (eventually_ge_atTop 0)).mono
        fun n hn _ => by exact_mod_cast hn
    · exact Eventually.of_forall fun _ he => (hi he).elim
  have nz : ∀ᶠ n in atTop, z n ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    change v i ≠ 0 at hi
    rcases lt_or_gt_of_ne hi with e|e
    · have neg := escape (z:=fun j => -z j i) (v:=-v i) hm
        (by simpa only [Int.cast_neg,mul_neg,neg_sub_neg,neg_sub,neg_zero] using (hz i).neg) (neg_pos.mpr e)
      filter_upwards [neg.eventually (eventually_gt_atTop 0)] with n hn he
      simp [he] at hn
    · filter_upwards [(escape hm (hz i) e).eventually (eventually_gt_atTop 0)] with n hn he
      simp [he] at hn
  have ok : ∀ᶠ n in atTop, ∀ a, act (F a) (liftW x) = 0 → -1 < act (F a) (liftW (z n)) := by
    apply eventually_all.mpr
    intro a
    have small : Tendsto (fun n => act (F a) (liftW (z n)) - (m n:ℝ)*act (F a) v)
        atTop (𝓝 0) := by
      have ee := tendsto_finsetSum univ fun i _ => (hz i).const_mul (F a i)
      simp only [mul_zero,sum_const_zero] at ee
      refine ee.congr' (Eventually.of_forall fun n => ?_)
      simp only [act,liftW,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (m n:ℝ)]
    filter_upwards [small.eventually (lt_mem_nhds (show (-1:ℝ)<0 by norm_num))] with n hn he
    exact hn.trans_le (sub_le_self _ (mul_nonneg (by positivity) (fail a he)))
  obtain ⟨n,hh,hh',hn,ho⟩ := ((zero _ hc.1).and (good.and (nz.and ok))).exists
  obtain ⟨a,ha,hu⟩ := h _ hh hh' hn
  exact hu.not_gt (ho a ha)
end Graviterra.Isolation

module
public import TetraStereo.LinearInteger
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Filter Topology
variable {d k : ℕ} {x : Word d} {g : Gaps d k}

def OftenLinear (g : Gaps d k) (x : Word d) :=
  ∃ K : ℤ, ∀ N : ℤ, ∃ B : ℤ, N ≤ B ∧ ∃ u : Gaps d k,
    respects g u ∧ (∀ w, valid B w → (win u w ↔ ray x w)) ∧
    ∀ a i, |u a i| ≤ K*B

theorem LinearPrice.often (h : LinearPrice g x) : OftenLinear g x := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,fun N => ⟨max N 1,le_max_left _ _,hK _ (by omega)⟩⟩

structure Along (g : Gaps d k) (x : Word d) (U : ℕ → Gaps d k) (m : ℕ → ℤ)
    (F : RealGaps d k) : Prop where
  order (n) : respects g (U n)
  test (n) (w) : valid (m n * (size x + 1)) w → (win (U n) w ↔ ray x w)
  pos (n) : 0 < m n
  high : Tendsto m atTop atTop
  conv (a i) : Tendsto (fun n => (U n a i:ℝ) / (m n:ℝ)) atTop (𝓝 (F a i))

theorem subsequence (h : OftenLinear g x) (hx : ∀ i, 0 ≤ x i) :
    ∃ U m F, Along g x U m F := by
  obtain ⟨K,hK⟩ := h
  let r := size x + 1
  have rp : 0 < r := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hx _) zero_lt_one
  choose B b U hu test cap using fun n : ℕ => hK (((n:ℤ)+1)*r)
  let m n := B n / r
  have lo (n : ℕ) : (n:ℤ)+1 ≤ m n := (Int.le_ediv_iff_mul_le rp).mpr (b n)
  have hi (n : ℕ) : 0 < m n := by have := lo n;omega
  have ht : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [eventually_ge_atTop t.toNat] with n hn
    have := lo n;omega
  let C : ℝ := 2*|(K:ℝ)| *(r:ℝ)
  let V n : RealGaps d k := fun a i => (U n a i:ℝ) / (m n:ℝ)
  have bd (n a i) : |V n a i| ≤ C := by
    have e : B n ≤ (m n + 1)*r := ((Int.ediv_lt_iff_lt_mul rp).mp
      (show B n / r < m n+1 from lt_add_one _)).le
    have up : B n ≤ 2*m n*r :=
      e.trans (mul_le_mul_of_nonneg_right (by have := hi n;omega) rp.le)
    have nonneg : 0 ≤ B n := (mul_nonneg (by omega) rp.le).trans (b n)
    have est := (cap n a i).trans (mul_le_mul (le_abs_self K) up nonneg (abs_nonneg K))
    unfold V
    rw [abs_div,abs_of_pos (show (0:ℝ)<m n by exact_mod_cast hi n)]
    apply (div_le_iff₀ (by exact_mod_cast hi n : (0:ℝ)<m n)).mpr
    unfold C
    have t1 : |(U n a i:ℝ)| ≤ |(K:ℝ)| *(2*(m n:ℝ)*r) := by exact_mod_cast est
    exact t1.trans_eq (by ring)
  have inc (n) : V n ∈ Set.Icc (fun _ _ => -C) (fun _ _ => C) :=
    ⟨fun a i => (abs_le.mp (bd _ _ _)).1,fun a i => (abs_le.mp (bd _ _ _)).2⟩
  obtain ⟨F,_,φ,hφ,lim⟩ := isCompact_Icc.tendsto_subseq inc
  refine ⟨U ∘ φ,m ∘ φ,F,fun n => hu (φ n),?_,fun n => hi _,ht.comp hφ.tendsto_atTop,
    fun a i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim a) i⟩
  intro n w hw
  exact test _ w ⟨hw.1,hw.2.1,hw.2.2.trans
    ((Int.le_ediv_iff_mul_le rp).mp (le_refl (m (φ n))))⟩
end Graviterra.Isolation

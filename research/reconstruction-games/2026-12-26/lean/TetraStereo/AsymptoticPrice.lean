module
public import TetraStereo.AsymptoticRecover
public import TetraStereo.AsymptoticOptimum
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


def price (P N : J → Set I) (t : ℝ) : ℕ := sInf {k | possibleAt P N t k}
def scaled (P N : J → Set I) (r : ℝ) (n : ℕ) (δ : ℝ) := δ^n * price P N (r-δ)
def exponent (r : ℝ) : ℝ := ((minpoly ℚ r).natDegree:ℝ)⁻¹

theorem root_bounds (ha : IsAlgebraic ℚ r) {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    0 < δ^exponent r ∧ δ^exponent r ≤ 1 ∧
      δ ≤ δ^exponent r * (δ^exponent r)^((minpoly ℚ r).natDegree - 1) := by
  have pos := minpoly.natDegree_pos ha.isIntegral
  unfold exponent
  refine ⟨by positivity,Real.rpow_le_one hd.le hu (by positivity),?_⟩
  rw [←pow_succ',Nat.sub_add_cancel pos,Real.rpow_inv_natCast_pow hd.le pos.ne']

theorem root_limit (ha : IsAlgebraic ℚ r) :
    Tendsto (fun δ : ℝ => δ^exponent r) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
  have pos := minpoly.natDegree_pos ha.isIntegral
  exact (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero
    (by unfold exponent;positivity)

variable [Fintype I] {c : ℝ}
theorem Program.upper (hr : 0 < r) (ha : IsAlgebraic ℚ r)
    (pr : Program P N r M n Set.univ (0,fun _ => c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      possibleAt P N (r-δ) (price P N (r-δ)) ∧ scaled P N r n δ ≤ c + C * δ^exponent r := by
  obtain ⟨y,_,pf,cost⟩ := pr
  obtain ⟨E,ep,seq⟩ := recover hr ha pf
  refine ⟨(Fintype.card J:ℝ)*E,by positivity,fun δ hd hu => ?_⟩
  obtain ⟨hp,he,hh⟩ := root_bounds ha hd hu
  obtain ⟨x,inx,win,near⟩ := seq δ _ hd hh hp he
  choose k eq using inx
  have ok : possibleAt P N (r-δ) (∑ j, k j) := by
    refine ⟨k,le_rfl,?_⟩
    rw [funext eq] at win
    exact win.2
  have le : price P N (r-δ) ≤ ∑ j, k j := Nat.sInf_le (s:={k|possibleAt P N (r-δ) k}) ok
  refine ⟨Nat.sInf_mem (s:={k|possibleAt P N (r-δ) k}) ⟨_,ok⟩,?_⟩
  have b := sum_le_sum (s:=univ) fun j _ => (le_abs_self _).trans (near j)
  simp only [eq,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at b
  have a : δ^n * price P N (r-δ) ≤ δ^n * (∑ j, (k j:ℝ)) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast le) (pow_nonneg hd.le _)
  change (∑ j, y j) ≤ c at cost
  unfold scaled;linarith

theorem Run.sandwich (hr : 0 < r) (ha : IsAlgebraic ℚ r)
    (H : Run P N r Set.univ n) (hn : 0 < n) :
    ∀ᶠ M : ℕ in atTop, ∃ c D E : ℝ, c ∈ ℚ⟮r⟯ ∧ 0 ≤ D ∧ 0 ≤ E ∧
      Program P N r M n Set.univ (0,fun _ => c) ∧
      (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), possibleAt P N (r-δ) (price P N (r-δ)) ∧
        c - D*δ ≤ scaled P N r n δ ∧ scaled P N r n δ ≤ c + E*δ^exponent r) ∧
      Tendsto (scaled P N r n) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  filter_upwards [H.optimum hr ha hn] with M hM
  obtain ⟨c,D,hc,_,dp,pr,lo⟩ := hM
  obtain ⟨E,ep,up⟩ := pr.upper hr ha
  have h : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), possibleAt P N (r-δ) (price P N (r-δ)) ∧
      c - D*δ ≤ scaled P N r n δ ∧ scaled P N r n δ ≤ c + E*δ^exponent r := by
    filter_upwards [lo,small_delta hr] with δ l hd
    obtain ⟨ok,e⟩ := up _ hd.1 hd.2.2
    exact ⟨ok,sub_le_iff_le_add.mpr (l _ ok),e⟩
  refine ⟨c,D,E,hc,dp,ep,pr,h,tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (h.mono fun _ z => z.2.1) (h.mono fun _ z => z.2.2)⟩
  · have id0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x:=c)).sub (id0.const_mul D)
  simpa using (tendsto_const_nhds (x:=c)).add ((root_limit ha).const_mul E)


end Graviterra.Capped.Peel

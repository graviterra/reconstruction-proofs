module
public import TetraStereo.InfiniteInterior
/-! # Graviterra · Terminal integrality and recovery at every larger grade

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth.Mixed
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {d m n : ℕ} {S : Finset I} {h : I → ℕ} {v : J → ℕ}

variable [Fintype I] [Fintype J] {r : ℝ} {x : J → ℕ} {y : J → ℝ}

variable {δ : ℝ}

def counts (v : J → ℕ) (y : J → ℝ) (r : ℝ) (j : J) := ⌊y j*r^(v j-1)⌋₊

omit [Fintype I] [Fintype J] in
theorem rounded (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun r : ℝ => (⌊b*r^n⌋₊:ℝ)/r^n) atTop (𝓝 b) := by
  have h₀ : Tendsto (fun r : ℝ => b - (r⁻¹)^n) atTop (𝓝 b) := by
    simpa [hn.ne'] using
      (tendsto_const_nhds (x:=b)).sub ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₀ tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [le_div_iff₀ (by positivity),inv_pow,sub_mul,inv_mul_cancel₀ (by positivity)]
    linarith [Nat.lt_floor_add_one (b*r^n)]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))

omit [Fintype I] in
theorem terminal (hy : Program P N h v y) (hr : 0 < r) (j) (hj : v j ≤ 1) :
    scaled v r (counts v (perturb v y δ) r) j = y j := by
  have he : perturb v y δ j = y j := by simp [perturb,buffer,hj.not_gt]
  rcases Nat.eq_zero_or_pos (v j) with e|e
  · simp [scaled,counts,he,hy.off j e]
  obtain ⟨n,hn⟩ := hy.integral j (by omega)
  simp [scaled,counts,he,hn,show v j = 1 by omega,hr.ne']

omit [Fintype I] in
theorem count_limit (hy : Program P N h v y) (hδ : 0 < δ) :
    Tendsto (fun r => scaled v r (counts v (perturb v y δ) r)) atTop (𝓝 (perturb v y δ)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  rcases le_or_gt (v j) 1 with hj|hj
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have e : perturb v y δ j = y j := by simp [perturb,buffer,hj.not_gt]
    exact e.trans (terminal (δ:=δ) hy hr j hj).symm
  · have hp : 0 ≤ perturb v y δ j :=
      add_nonneg (hy.nn _) (mul_nonneg hδ.le (buffer_pos _ _))
    apply (rounded _ hp (v j-1) (by omega)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    change _ = (⌊perturb v y δ j*r^(v j-1)⌋₊:ℝ)*r/r^v j
    rw [show r^v j = r^(v j-1)*r by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
    field_simp

theorem recover_words (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hy : Program P N h v y) (hδ : 0 < δ) :
    ∀ᶠ r in atTop, wins P N r (counts v (perturb v y δ) r) := by
  have hr := eventually_gt_atTop (0:ℝ)
  let X := counts v (perturb v y δ)
  have h₁ (i) : ∀ᶠ r in atTop, demand h r⁻¹ i ≤ margin P N h v r⁻¹ (scaled v r (X r)) i := by
    rcases le_or_gt (h i) 1 with hi|hi
    · have he : h i = 1 := by have := g.pos i (mem_univ _);omega
      filter_upwards [hr] with r hr
      have eg (A : J → Set I) (n) (ha : ∀ j, i ∈ A j → v j ≤ n) (hn : n ≤ 1) :
          gainAt A v (scaled v r (X r)) i r⁻¹ n = gainAt A v y i 0 n := by
        apply sum_congr rfl
        intro j _
        split
        · rename_i hh
          have h₄ := ha j hh
          rw [show scaled v r (X r) j = y j from terminal hy hr j (h₄.trans hn)]
          rcases Nat.eq_zero_or_pos (v j) with e|e
          · rw [hy.off j e];simp
          · rw [show n-v j = 0 by omega];simp
        · rfl
      rw [margin,eg P _ (g.gain i (mem_univ _)) hi,
        eg N _ (fun j hj => by have := g.loss i (mem_univ _) j hj;omega) (by omega)]
      simpa [demand,he,margin] using hy.feasible i
    · have hl : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero
      have hm := (continuous_margin P N h v i).continuousAt.tendsto.comp
        (hl.prodMk_nhds (count_limit hy hδ))
      exact ((hl.pow (h i-1)).eventually_lt hm (strict g hy hδ i hi)).mono fun _ e => e.le
  filter_upwards [hr,eventually_all.mpr h₁] with r hr h'
  exact (normalized g hd hr).mpr h'

end Graviterra.Capped.Depth.Mixed

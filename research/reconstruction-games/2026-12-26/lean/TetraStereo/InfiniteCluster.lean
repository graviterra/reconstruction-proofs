module
public import TetraStereo.InfiniteBridge
/-! # Graviterra · Every accumulation point satisfies the mixed program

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

variable {a : ℕ → ℝ} {X : ℕ → J → ℕ}

theorem stable {f : ℕ → ℕ} {b : ℝ} (hb : Tendsto (fun i => (f i:ℝ)) atTop (𝓝 b)) :
    ∃ n, b = (n:ℕ) ∧ ∀ᶠ i in atTop, f i = n := by
  have h₁ : ∀ᶠ i in atTop, b-1/2 < (f i:ℝ) ∧ (f i:ℝ) < b+1/2 :=
    (hb.eventually_const_lt (by linarith)).and (hb.eventually_lt_const (by linarith))
  obtain ⟨j,hl,hr⟩ := h₁.exists
  have e : ∀ᶠ i in atTop, f i = f j := by
    filter_upwards [h₁] with i hi
    have l : (f i:ℝ) < f j + 1 := by linarith
    have r : (f j:ℝ) < f i + 1 := by linarith
    have l' : f i < f j + 1 := by exact_mod_cast l
    have r' : f j < f i + 1 := by exact_mod_cast r
    omega
  exact ⟨f j,tendsto_nhds_unique hb
    (tendsto_const_nhds.congr' (e.mono (fun _ h => by simp [h]))),e⟩

theorem cluster (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (ha : Tendsto a atTop atTop) (hw : ∀ᶠ n in atTop, wins P N (a n) (X n))
    (hy : Tendsto (fun n => scaled v (a n) (X n)) atTop (𝓝 y)) : Program P N h v y := by
  have h₁ (j) := tendsto_pi_nhds.mp hy j
  have h₂ := ha.eventually (eventually_gt_atTop 0)
  refine ⟨fun j => ?_,fun j hj => ?_,fun j hj => ?_,fun i => ?_⟩
  · apply ge_of_tendsto (h₁ j)
    filter_upwards [h₂] with n hn;unfold scaled;positivity
  · have hz : ∀ᶠ n in atTop, scaled v (a n) (X n) j = 0 := by
      filter_upwards [h₂,ha.eventually (eventually_gt_atTop (y j+1)),
        (h₁ j).eventually_lt_const (show y j < y j+1 by linarith)] with n hn ht he
      by_cases h : X n j = 0
      · simp [scaled,h]
      have h₃ : 1 ≤ (X n j:ℝ) := by exact_mod_cast (show 1 ≤ X n j by omega)
      simp only [scaled,hj,pow_zero,div_one] at he
      exact (he.not_ge (ht.le.trans (le_mul_of_one_le_left hn.le h₃))).elim
    exact tendsto_nhds_unique (h₁ j) (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))
  · have hc : Tendsto (fun n => (X n j:ℝ)) atTop (𝓝 (y j)) := by
      apply (h₁ j).congr'
      filter_upwards [h₂] with n hn
      simp [scaled,hj,hn.ne']
    obtain ⟨n,e,_⟩ := stable hc
    exact ⟨n,e⟩
  · have h₃ : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero.comp ha
    have h₄ := (continuous_margin P N h v i).continuousAt.tendsto.comp (h₃.prodMk_nhds hy)
    apply le_of_tendsto_of_tendsto (h₃.pow (h i-1)) h₄
    filter_upwards [h₂,hw] with n hn hh
    exact (normalized g hd hn).mp hh i

theorem cost_limit [Nonempty I] (g : Graded P N univ p h v)
    (ha : Tendsto a atTop atTop)
    (hy : Tendsto (fun n => scaled v (a n) (X n)) atTop (𝓝 y)) :
    Tendsto (fun n => ((∑ j, X n j:ℕ):ℝ)/(a n)^(p.length-1)) atTop
      (𝓝 (charge v p.length 0 y)) := by
  have h₃ : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero.comp ha
  apply ((continuous_charge v p.length).continuousAt.tendsto.comp
    (h₃.prodMk_nhds hy)).congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  simpa only [Nat.cast_sum,Function.comp_apply] using fee_norm g hn (X n)

end Graviterra.Capped.Depth.Mixed

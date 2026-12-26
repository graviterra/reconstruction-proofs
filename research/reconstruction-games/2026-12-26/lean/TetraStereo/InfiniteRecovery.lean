module
public import TetraStereo.InfiniteRound
/-! # Graviterra · A recovery family for every feasible mixed profile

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

theorem recovery (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hy : Program P N h v y) :
    ∃ X : ℝ → J → ℕ, (∀ᶠ r in atTop, wins P N r (X r)) ∧
      Tendsto (fun r => scaled v r (X r)) atTop (𝓝 y) := by
  let S (r : ℝ) : Set ℝ := {d | ∃ x, wins P N r x ∧ dist (scaled v r x) y = d}
  have ex : ∀ᶠ r in atTop, ∃ x, wins P N r x ∧
      dist (scaled v r x) y < sInf (S r)+r⁻¹ := by
    filter_upwards [eventually_gt_atTop (0:ℝ),recover_words g hd hy zero_lt_one] with r hr hw
    have ne : (S r).Nonempty := ⟨_,_,hw,rfl⟩
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := exists_lt_of_csInf_lt ne
      (lt_add_of_pos_right (sInf (S r)) (inv_pos.mpr hr))
    exact ⟨x,hx,he⟩
  have ex' (r) : ∃ x, 0 < r → (S r).Nonempty →
      wins P N r x ∧ dist (scaled v r x) y < sInf (S r)+r⁻¹ := by
    by_cases h : 0 < r ∧ (S r).Nonempty
    · obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := exists_lt_of_csInf_lt h.2
        (lt_add_of_pos_right (sInf (S r)) (inv_pos.mpr h.1))
      exact ⟨x,fun _ _ => ⟨hx,he⟩⟩
    exact ⟨0,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose X hx using ex'
  have hX : ∀ᶠ r in atTop, wins P N r (X r) ∧ dist (scaled v r (X r)) y < sInf (S r)+r⁻¹ := by
    filter_upwards [eventually_gt_atTop (0:ℝ),ex] with r hr he
    obtain ⟨_,hw,_⟩ := he
    exact hx r hr ⟨_,_,hw,rfl⟩
  refine ⟨X,hX.mono fun _ h => h.1,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have h₁ := Metric.tendsto_nhds.mp (perturb_lim v y) (ε/3) (by positivity)
  have h₀ : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,ht⟩ := (h₀.and h₁).exists
  have hs : 0 < δ := hδ
  have h₂ := Metric.tendsto_nhds.mp (count_limit hy hs) (ε/3) (by positivity)
  have h₃ := (tendsto_inv_atTop_zero (𝕜:=ℝ)).eventually_lt_const (show 0 < ε/3 by positivity)
  filter_upwards [hX,h₂,h₃,recover_words g hd hy hs] with r hX h₂ h₃ hw
  let z := scaled v r (counts v (perturb v y δ) r)
  have hb : BddBelow (S r) := ⟨0,by rintro _ ⟨_,_,rfl⟩;exact dist_nonneg⟩
  have hl : sInf (S r) ≤ dist z y := csInf_le hb ⟨_,hw,rfl⟩
  change dist z (perturb v y δ) < ε/3 at h₂
  linarith [hX.2,dist_triangle z (perturb v y δ) y]

theorem charge_recover [Nonempty I] (g : Graded P N univ p h v)
    {X : ℝ → J → ℕ} (hy : Tendsto (fun r => scaled v r (X r)) atTop (𝓝 y)) :
    Tendsto (fun r => ((∑ j, X r j:ℕ):ℝ)/r^(p.length-1)) atTop
      (𝓝 (charge v p.length 0 y)) := by
  have h₃ : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 (0:ℝ)) := tendsto_inv_atTop_zero
  apply ((continuous_charge v p.length).continuousAt.tendsto.comp
    (h₃.prodMk_nhds hy)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simpa only [Nat.cast_sum,Function.comp_apply] using fee_norm g hr (X r)

theorem lower [Nonempty I] {W : ℝ → ℕ} {c : ℝ} (g : Graded P N univ p h v)
    (hd : ∀ j, Disjoint (P j) (N j)) (hw : Digits.RealPrice P N W)
    (lim : Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 c))
    (hy : Program P N h v y) : c ≤ charge v p.length 0 y := by
  obtain ⟨X,hX,h⟩ := recovery g hd hy
  apply le_of_tendsto_of_tendsto lim (charge_recover g h)
  filter_upwards [hX,eventually_gt_atTop (0:ℝ)] with r hr hp
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cheapest hw hp.le hr)) (by positivity)

end Graviterra.Capped.Depth.Mixed

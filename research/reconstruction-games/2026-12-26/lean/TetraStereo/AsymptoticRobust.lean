module
public import TetraStereo.AsymptoticSharp
public import TetraStereo.SynthesisCost
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

open Capped Capped.Peel Endpoint
variable {V : Type} [Fintype V] {C : Set V → Set V} {i : V} {A : Set V}
variable {W : ℝ → ℕ}

/-- The normalization of equation (8), with positive real powers. -/
def normalizedError (r c : ℝ) (h : ℕ) (W : ℝ → ℕ) (δ : ℝ) :=
  δ ^ ((h:ℝ) - exponent r) * |(W δ:ℝ)-c/δ^h|

theorem normalized_eq (hd : 0 < δ) :
    normalizedError r c h W δ = |δ^h*(W δ:ℝ)-c| / δ^exponent r := by
  unfold normalizedError
  rw [Real.rpow_sub hd,Real.rpow_natCast,div_mul_eq_mul_div,←abs_of_pos (pow_pos hd h),
    ←abs_mul,abs_of_pos (pow_pos hd h),mul_sub,mul_div_cancel₀ _ (pow_pos hd h).ne']

omit [Fintype I] in
theorem rate_bound (hr : 0 < r) (ha : IsAlgebraic ℚ r)
    {P N : J → Set I} (H : Leading P N r h c)
    (eq : ∀ᶠ δ in 𝓝[>] (0:ℝ), price P N (r-δ) = W δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      c-B*δ ≤ δ^h*(W δ:ℝ) ∧ normalizedError r c h W δ ≤ B := by
  obtain ⟨D,E,dp,ep,rate⟩ := H.2.2.2.2.2
  refine ⟨max D E,dp.trans (le_max_left _ _),?_⟩
  filter_upwards [small_delta hr,rate,eq] with δ hd hδ ew
  obtain ⟨a,b,hb⟩ := root_bounds ha hd.1 hd.2.2
  have g := hb.trans (mul_le_of_le_one_right a.le (pow_le_one₀ a.le b))
  obtain ⟨_,lower,upper⟩ := hδ
  rw [scaled,ew] at lower upper
  rw [normalized_eq hd.1,div_le_iff₀ a,abs_le]
  have d := mul_le_mul_of_nonneg_right (le_max_left D E) hd.1.le
  have u := mul_le_mul_of_nonneg_right (le_max_right D E) a.le
  have t := mul_le_mul (le_max_left D E) g hd.1.le (dp.trans (le_max_left D E))
  exact ⟨by linarith,by linarith,by linarith⟩

/-- No assumption on the pole menu or on the actual active rows.
The charge count is exactly the prescribed order for the closure itself. -/
theorem closure_rates (cl : Closed C) (hr : 0 < r) (hc : c ≠ 0)
    (cut : ∀ t : ℝ, 0 ≤ t → ((∃ k, Budget C i A t k) ↔ t < r))
    (least : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Budget C i A (r-δ) k ↔ W δ ≤ k)
    (lim : Tendsto (fun δ => δ^h*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Run (plus A (C:=C) (i:=i)) (minus A) r Set.univ h ∧
    Leading (plus A (C:=C) (i:=i)) (minus A) r h c ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      c-B*δ ≤ δ^h*(W δ:ℝ) ∧ normalizedError r c h W δ ≤ B := by
  have bad (k) : ¬ Budget C i A r k := fun e => (lt_irrefl r) ((cut r hr.le).mp ⟨k,e⟩)
  let _ : Nonempty A := has_rival bad
  let _ : Nonempty (Poles C i) := by
    obtain ⟨X,_⟩ := Capped.extend (C:=C) (i:=i) ⟨∅,cl.empty⟩ (by simp)
    exact ⟨X⟩
  have dis (e : Poles C i) : Disjoint (plus A e) (minus A e) := by
    apply Set.disjoint_left.mpr
    exact fun _ hp hn => hn (cl.ext _ (Set.mem_insert_of_mem _ hp))
  have eq (t) (ht : 0 ≤ t) :
      Positive (plus A (C:=C) (i:=i)) (minus A) t ↔ t < r :=
    (positive_iff cl ht).trans (cut t ht)
  obtain ⟨ha,m,a,run,_,_,_,hl⟩ := finite_threshold hr dis
    (fun t ht => (eq t ht).mpr) (fun e => lt_irrefl r ((eq _ hr.le).mp e))
  have ew : ∀ᶠ δ in 𝓝[>] (0:ℝ), price (plus A (C:=C) (i:=i)) (minus A) (r-δ) = W δ := by
    filter_upwards [least,small_delta hr] with δ hd hs
    exact price_eq cl (sub_nonneg.mpr hs.2.1) (W δ) hd
  have ht : Tendsto (fun δ => δ^m*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    apply hl.2.2.1.congr'
    filter_upwards [ew] with δ e
    rw [scaled,e]
  obtain ⟨rfl,rfl⟩ := unique_leading hc hl.1.ne' lim ht
  exact ⟨run,hl,rate_bound hr ha hl ew⟩


end Graviterra.Cost

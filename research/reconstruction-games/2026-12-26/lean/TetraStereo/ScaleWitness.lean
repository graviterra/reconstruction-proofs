module
public import TetraStereo.ScaleRational
public import TetraStereo.ContrastGrowth
/-! Graviterra · Simultaneous sharp contrast and law prescription. -/
open Matrix Filter Topology Finset Graviterra.Laws Graviterra.Absorption
open scoped Classical
@[expose] public noncomputable section
namespace Graviterra.Construction
variable {n : ℕ}
def small_output (B : Table n) (H C : ℝ) :=
  ∀ i, |(output (transform 0 B) i:ℝ)| * H^n ≤ C

theorem output_upper {N a α : ℝ} {B : Table n} (hn : 0 < N) (ha : 0 < a)
    (hw : ∀ i j, |(B i j:ℝ) - α * (physical 0 i j:ℝ)| < a*N)
    (ht : a^(n+1)/2 < (transform 0 B none none:ℝ)) :
    small_output B (a*N) (8*N^(n+1)) := by
  have h0 : 0 < (transform 0 B none none:ℝ) := lt_trans (by positivity) ht
  have e : transform 0 B none none ≠ 0 := by exact_mod_cast h0.ne'
  intro i
  have h := output_size (fun i j => (hw i j).le) e i
  rw [abs_of_pos h0] at h
  have hl := (mul_le_mul_of_nonneg_left ht.le
    (abs_nonneg (output (transform 0 B) i:ℝ))).trans h
  apply le_of_mul_le_mul_left _ ha
  rw [mul_pow,pow_succ N]
  rw [pow_succ] at hl
  linarith [mul_le_mul_of_nonneg_right hl (pow_nonneg hn.le n)]

theorem sharp_pair (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {u v : Index (n+1) → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hus : ∑ i, u i = 1) (hvs : ∑ i, v i = 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    ∃ (B : Table (n+1)) (x y : Index (n+1) → ℝ),
    (∀ j, j ≠ 0 → B (some j) (some j) = 0) ∧
    whole α B (physical 0) y ∧ whole α (tr B) (physical 0) x ∧
    Single α B (physical 0) y ∧ Single α (tr B) (physical 0) x ∧
    (∀ i, 0 < x i ∧ |x i / (∑ j, x j) - u i| < ε) ∧
    (∀ i, 0 < y i ∧ |y i / (∑ j, y j) - v i| < ε) ∧
    (∀ i j, |(B i j : ℝ) - α * (physical 0 i j : ℝ)| < ρ) ∧
    c*ρ^(n+2) < (transform 0 B none none:ℝ) ∧
    small_output B ρ C ∧ small_output (tr B) ρ C := by
  obtain ⟨N,hN,h⟩ := sharp_prescription α ha hd hu hv hus hvs he
  have hlim : Tendsto (fun ρ : ℝ => ρ/N) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have g : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
    refine ⟨?_,g.mono fun _ hr => div_pos hr hN⟩
    have hzero : Tendsto (fun ρ : ℝ => ρ/N) (𝓝 0) (𝓝 (0/N)) :=
      tendsto_id.div_const N
    rw [zero_div] at hzero
    exact hzero.mono_left nhdsWithin_le_nhds
  refine ⟨1/(2*N^(n+2)),8*N^(n+2),by positivity,by positivity,?_⟩
  filter_upwards [hlim.eventually h,self_mem_nhdsWithin] with ρ hh hρ
  obtain ⟨B,x,y,hz,hr,hl,sy,sx,hx,hy,hw,ht⟩ := hh
  have hu' := output_upper hN (div_pos (show 0 < ρ from hρ) hN) hw ht
  have hw' (i j) : |(tr B i j:ℝ) - α * (physical 0 i j:ℝ)| < ρ/N*N := by
    rw [← physical_tr (0:Fin (n+2))];exact hw j i
  have ht' : (ρ/N)^(n+2)/2 < (transform 0 (tr B) none none:ℝ) := by
    rw [← transform_tr];exact ht
  have hv' := output_upper hN (div_pos (show 0 < ρ from hρ) hN) hw' ht'
  rw [div_mul_cancel₀ _ hN.ne'] at hu' hv'
  refine ⟨B,x,y,hz,hr,hl,sy,sx,hx,hy,?_,?_,hu',hv'⟩
  · simpa only [div_mul_cancel₀ _ hN.ne'] using hw
  · apply lt_of_eq_of_lt _ ht
    rw [div_pow]
    field_simp

end Graviterra.Construction

